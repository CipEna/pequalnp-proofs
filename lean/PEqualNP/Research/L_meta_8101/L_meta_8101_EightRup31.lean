import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup30

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d17464 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 80 ∨ v 230 ∨ ¬ v 25 ∨ ¬ v 83 ∨ ¬ v 69 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 118 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : v 26 := u7x2 (d16747 v h) b4 (neg2 b69) (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b34 : ¬ v 34 := u7x2 (d9148 v h) (neg2 b30) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b144 : ¬ v 144 := u4x0 (d14904 v h) (neg2 b261) (neg2 b5) (neg2 b6)
  have b14 : v 14 := u10x0 (d17463 v h) b144 b194 b158 (neg2 b38) (neg2 b30) (neg2 b80) b230 (neg2 b69) (neg2 b70)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b23 : v 23 := u6x5 (d11585 v h) (neg2 b74) b13 b215 b179 b251
  have b37 : ¬ v 37 := u4x2 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b39)
  have b10 : ¬ v 10 := u4x0 h.g2.c220 (neg2 b14) (neg2 b21) (neg2 b23)
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d17465 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 33 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b76 : v 76 := u9x0 (d17448 v h) b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b69 : v 69 := u5x1 h.g12.c1365 b18 (neg2 b74) b71 (neg2 b76)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b80 : v 80 := u14x0 (d17461 v h) (neg2 b69) (neg2 b21) (neg2 b74) b57 b33 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b5 : ¬ v 5 := u17x0 (d17464 v h) (neg2 b30) (neg2 b80) b230 (neg2 b25) (neg2 b83) (neg2 b69) (neg2 b21) (neg2 b74) b118 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) (neg2 b3) b18
  have b59 : ¬ v 59 := u13x1 (d17455 v h) b5 b27 (neg2 b6) b67 (neg2 b21) b57 b33 (neg2 b76) b153 b189 (neg2 b79) b17
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  exact u15x15 (d17458 v h) b5 (neg2 b62) b198 (neg2 b96) b27 (neg2 b6) b67 b75 (neg2 b21) b57 (neg2 b76) b153 b189 (neg2 b79) b17

theorem d17466 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 59 ∨ v 25 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ v 106 ∨ v 57 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b29 : ¬ v 29 := u11x2 (d17440 v h) b5 (neg2 b59) (neg2 b82) b66 b57 b33 (neg2 b27) b106 b153 b189
  have b32 : v 32 := u5x4 h.g13.c1577 b25 b29 b66 (neg2 b79)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b37 : v 37 := u5x1 h.g15.c1827 b33 (neg2 b82) b67 b40
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d17467 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 78 ∨ v 77 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59) (neg2 b63)

theorem d17468 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 78 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u7x0 (d17467 v h) b80 (neg2 b5) (neg2 b59) b78 b77 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  exact u4x4 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59) (neg2 b60)

theorem d17469 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 20 ∨ v 78 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ v 106 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b5 : v 5 := u12x0 (d17466 v h) (neg2 b59) b25 (neg2 b82) b66 (neg2 b27) b106 b57 b33 b153 b189 (neg2 b79)
  have b80 : v 80 := u7x0 (d17468 v h) (neg2 b5) (neg2 b59) b78 b77 (neg2 b6) (neg2 b70)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b69 : v 69 := u9x0 (d16746 v h) b26 (neg2 b29) (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b7 : v 7 := u7x6 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b201 : ¬ v 201 := u3x0 h.g29.c3769 (neg2 b82) b36
  have b165 : ¬ v 165 := u3x0 h.g26.c3537 (neg2 b82) b36
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d17470 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 63 ∨ v 256 ∨ ¬ v 96 ∨ v 341 ∨ ¬ v 6 ∨ v 250 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ v 120 ∨ ¬ v 27 ∨ v 106 ∨ v 118 ∨ v 57 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 365 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b61 : v 61 := u5x1 h.g20.c2792 b57 b66 b67 (neg2 b96)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b23 : ¬ v 23 := u4x1 h.g6.c500 (neg2 b21) (neg2 b61) (neg2 b63)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b343 : v 343 := u5x4 (d17027 v h) b252 (neg2 b79) b341 b342
  have b367 : v 367 := u5x1 (d17069 v h) b256 b365 (neg2 b76) b366
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  exact u3x3 h.g54.c7314 (neg2 b367) (neg2 b216) b23

theorem d17471 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 80 ∨ ¬ v 63 ∨ ¬ v 96 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 21 ∨ v 66 ∨ v 57 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b61 : v 61 := u5x1 h.g20.c2792 b57 b66 b67 (neg2 b96)
  exact u4x4 h.g2.c192 (neg2 b9) (neg2 b13) (neg2 b61) (neg2 b63)

theorem d17472 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 78 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 75 ∨ v 118 ∨ v 57 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b7 : v 7 := u11x0 (d17471 v h) b80 (neg2 b63) (neg2 b96) (neg2 b20) b78 (neg2 b21) b66 b57 b153 b189
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b61 : ¬ v 61 := u4x2 h.g8.c696 (neg2 b37) (neg2 b39) (neg2 b63)
  have b154 : v 154 := u8x1 (d17414 v h) (neg2 b96) b58 b4 b118 b156 b120 (neg2 b70)
  have b62 : v 62 := u5x2 h.g21.c2891 b58 b61 b71 (neg2 b96)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b38 : ¬ v 38 := u4x0 h.g8.c698 (neg2 b39) (neg2 b62) (neg2 b63)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d17473 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 33 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b76 : v 76 := u9x0 (d17448 v h) b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u10x0 (d17465 v h) b33 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b59 : ¬ v 59 := u19x0 (d17469 v h) (neg2 b20) b78 b25 (neg2 b6) (neg2 b21) (neg2 b82) b66 (neg2 b27) b106 b57 b33 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b18
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b63 : v 63 := u5x3 h.g21.c2906 b59 b73 b74 (neg2 b96)
  have b5 : v 5 := u22x0 (d17470 v h) (neg2 b63) b256 (neg2 b96) b341 (neg2 b6) b250 (neg2 b34) (neg2 b21) b66 b120 (neg2 b27) b106 b118 b57 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) b365 b18
  have b80 : v 80 := u19x0 (d17472 v h) (neg2 b5) (neg2 b63) (neg2 b96) b78 b77 (neg2 b6) (neg2 b34) (neg2 b21) b66 (neg2 b75) b118 b57 (neg2 b76) b71 b153 b189 (neg2 b70) b18
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b69 : v 69 := u9x0 (d16746 v h) b26 (neg2 b29) (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b7 : v 7 := u7x6 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b201 : ¬ v 201 := u3x0 h.g29.c3769 (neg2 b82) b36
  have b165 : ¬ v 165 := u3x0 h.g26.c3537 (neg2 b82) b36
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d17474 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 58 ∨ v 26 ∨ v 29 ∨ v 5 ∨ ¬ v 59 ∨ v 160 ∨ v 196 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 75 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b62 : ¬ v 62 := u4x3 h.g7.c604 (neg2 b27) (neg2 b30) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b61 : v 61 := u5x1 h.g21.c2890 b58 b62 b71 b72
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u11x11 (d12851 v h) b5 b233 b196 b22 b197 b161 b198 b234 b162 b160 b38

theorem d17475 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 59 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 106 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b29 : ¬ v 29 := u11x2 (d17440 v h) b5 (neg2 b59) (neg2 b82) b66 b57 b33 (neg2 b27) b106 b153 b189
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b72 : v 72 := u16x0 (d17474 v h) b58 b26 b29 b5 (neg2 b59) b160 b196 (neg2 b21) (neg2 b27) (neg2 b75) (neg2 b76) b71 b153 b189 (neg2 b79)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b19 : v 19 := u10x1 (d16293 v h) b5 b126 b162 b234 b198 b160 b196 b124 b106
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  exact u4x4 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59) (neg2 b64)

theorem d17479 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 69 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 ∨ ¬ v 75 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  exact u11x11 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6

theorem d17481 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 72 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 59 ∨ ¬ v 27 ∨ v 71 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g7.c604 (neg2 b27) (neg2 b30) (neg2 b59)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d17483 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 95 ∨ v 78 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 59 ∨ ¬ v 21 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b60 : v 60 := u5x0 h.g21.c3037 b61 b78 (neg2 b95) b80
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  exact u3x3 h.g22.c3179 (neg2 b111) (neg2 b75) b20

theorem d17484 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 95 ∨ v 78 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 66 ∨ v 57 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b60 : v 60 := u5x0 h.g21.c3037 b61 b78 (neg2 b95) b80
  have b64 : v 64 := u5x4 h.g20.c2796 b57 b61 b66 (neg2 b95)
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  exact u4x4 h.g8.c694 (neg2 b36) (neg2 b40) (neg2 b60) (neg2 b64)

theorem d17485 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 78 ∨ v 26 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 57 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b19 : ¬ v 19 := u8x0 (d17483 v h) (neg2 b95) b78 b80 (neg2 b5) (neg2 b59) (neg2 b21) (neg2 b75)
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b61 : v 61 := u10x0 (d17484 v h) (neg2 b95) b78 b80 (neg2 b5) (neg2 b59) b66 b57 b153 b189
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b64 : v 64 := u5x4 h.g20.c2838 b58 b69 b62 b71
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b32 : ¬ v 32 := u4x1 h.g7.c606 (neg2 b27) (neg2 b59) (neg2 b64)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  exact u5x5 h.g14.c1619 b26 b69 b30 b71 b32

theorem d17486 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 96 ∨ ¬ v 5 ∨ ¬ v 59 ∨ ¬ v 34 ∨ v 66 ∨ v 57 ∨ v 71 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b62 : v 62 := u5x2 h.g21.c2891 b58 b61 b71 (neg2 b96)
  have b11 : ¬ v 11 := u4x1 h.g2.c184 (neg2 b5) (neg2 b59) (neg2 b62)
  have b38 : ¬ v 38 := u4x0 h.g8.c698 (neg2 b39) (neg2 b62) (neg2 b63)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17487 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 75 ∨ v 57 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b61 : v 61 := u10x0 (d17486 v h) (neg2 b96) (neg2 b5) (neg2 b59) (neg2 b34) b66 b57 b71 b153 b189
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b62 : v 62 := u5x2 h.g20.c2837 b58 b69 b71 (neg2 b96)
  exact u4x4 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61) (neg2 b62)

theorem d17488 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 156 ∨ v 120 ∨ v 115 ∨ ¬ v 27 ∨ v 101 ∨ v 118 ∨ v 116 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b25 : v 25 := u4x2 (d17111 v h) b116 b115 (neg2 b78)
  exact u13x13 (d16662 v h) (neg2 b26) b153 b189 (neg2 b34) (neg2 b76) b120 b156 (neg2 b27) (neg2 b25) b18 (neg2 b70) (neg2 b3) b118

theorem d17489 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 95 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 78 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 118 ∨ v 57 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b26 : v 26 := u21x2 (d17485 v h) (neg2 b95) b78 b80 (neg2 b5) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b27) (neg2 b75) b57 (neg2 b76) b71 b153 b189 b18
  have b19 : ¬ v 19 := u8x0 (d17483 v h) (neg2 b95) b78 b80 (neg2 b5) (neg2 b59) (neg2 b21) (neg2 b75)
  have b61 : v 61 := u10x0 (d17484 v h) (neg2 b95) b78 b80 (neg2 b5) (neg2 b59) b66 b57 b153 b189
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b25 : ¬ v 25 := u13x8 (d16662 v h) (neg2 b26) b153 b189 (neg2 b34) (neg2 b76) b120 b156 (neg2 b27) b18 (neg2 b70) (neg2 b3) b118
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b32 : v 32 := u5x4 h.g14.c1595 b25 b29 b30 (neg2 b79)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61)
  exact u5x5 h.g20.c2841 b58 b69 b62 (neg2 b95) b64

theorem d17490 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 256 ∨ ¬ v 40 ∨ v 148 ∨ v 219 ∨ v 183 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 34 ∨ v 118 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : v 4 := u7x0 (d16747 v h) (neg2 b69) b26 (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  exact u8x8 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183 b16

theorem d17491 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 95 ∨ v 243 ∨ ¬ v 5 ∨ ¬ v 59 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 94 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 118 ∨ v 57 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b206 : ¬ v 206 := u3x0 h.g29.c3804 (neg2 b95) b61
  have b170 : ¬ v 170 := u3x0 h.g27.c3572 (neg2 b95) b61
  have b64 : v 64 := u5x4 h.g20.c2796 b57 b61 b66 (neg2 b95)
  have b32 : ¬ v 32 := u4x1 h.g7.c606 (neg2 b27) (neg2 b59) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b69 : ¬ v 69 := u12x0 (d17490 v h) b256 (neg2 b40) b148 b219 b183 b26 (neg2 b80) (neg2 b34) b118 (neg2 b70) (neg2 b79)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b29 : ¬ v 29 := u9x2 (d16746 v h) b69 b26 (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b244 : ¬ v 244 := u4x1 (d17288 v h) b94 b243 b242
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b37 : ¬ v 37 := u4x2 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b38)
  have b172 : ¬ v 172 := u5x3 (d17189 v h) (neg2 b82) b37 b171 b170
  have b208 : ¬ v 208 := u5x2 (d17244 v h) (neg2 b82) b37 b207 b206
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d17492 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 80 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 94 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 118 ∨ v 57 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b96 : ¬ v 96 := u17x0 (d17487 v h) (neg2 b5) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b75) b57 (neg2 b76) b71 b153 b189 b18
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b61 : v 61 := u23x0 (d17491 v h) b26 (neg2 b80) (neg2 b95) b243 (neg2 b5) (neg2 b59) (neg2 b34) (neg2 b21) b94 (neg2 b82) b66 (neg2 b27) (neg2 b75) b118 b57 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b18
  have b29 : ¬ v 29 := u4x1 h.g7.c603 (neg2 b27) (neg2 b59) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d17493 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 78 ∨ v 6 ∨ ¬ v 21 ∨ v 94 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 106 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b5 : v 5 := u20x0 (d17475 v h) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) (neg2 b82) b66 (neg2 b27) (neg2 b75) b106 b57 b33 (neg2 b76) b71 b153 b189 (neg2 b79)
  have b96 : ¬ v 96 := u17x0 (d17487 v h) (neg2 b5) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b75) b57 (neg2 b76) b71 b153 b189 b18
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b80 : v 80 := u21x0 (d17489 v h) (neg2 b95) (neg2 b5) (neg2 b59) b78 b6 (neg2 b34) (neg2 b21) b66 (neg2 b27) (neg2 b75) b118 b57 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) (neg2 b3) b18
  have b26 : v 26 := u21x0 (d17492 v h) (neg2 b80) (neg2 b5) (neg2 b59) b6 (neg2 b34) (neg2 b21) b94 (neg2 b82) b66 (neg2 b27) (neg2 b75) b118 b57 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b18
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b25 : ¬ v 25 := u13x8 (d16662 v h) (neg2 b26) b153 b189 (neg2 b34) (neg2 b76) b120 b156 (neg2 b27) b18 (neg2 b70) (neg2 b3) b118
  exact u5x5 h.g14.c1594 b25 b29 b30 (neg2 b79) (neg2 b80)

theorem d17494 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 61 ∨ v 5 ∨ ¬ v 63 ∨ ¬ v 82 ∨ v 74 ∨ v 33 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b13 : ¬ v 13 := u4x1 h.g2.c192 (neg2 b9) (neg2 b61) (neg2 b63)
  exact u4x4 (d7878 v h) b74 b13 b5 (neg2 b68)

theorem d17495 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 126 ∨ v 162 ∨ ¬ v 63 ∨ v 198 ∨ ¬ v 96 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 21 ∨ ¬ v 82 ∨ v 66 ∨ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b61 : v 61 := u5x1 h.g20.c2792 b57 b66 b67 (neg2 b96)
  have b37 : v 37 := u9x0 (d17494 v h) (neg2 b61) b5 (neg2 b63) (neg2 b82) b74 b33 b153 b189
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d17496 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 154 ∨ ¬ v 8 ∨ v 29 ∨ ¬ v 7 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 6 ∨ ¬ v 34 ∨ v 156 ∨ v 120 ∨ v 74 ∨ v 118 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b16 : v 16 := u5x4 h.g10.c1128 b6 b73 (neg2 b70) b14
  have b72 : ¬ v 72 := u5x4 h.g10.c1118 b6 b73 b74 b14
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b4 : ¬ v 4 := u4x0 h.g3.c265 (neg2 b16) (neg2 b34) (neg2 b40)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  exact u6x6 (d16692 v h) (neg2 b58) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)

theorem d17497 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ ¬ v 8 ∨ v 73 ∨ v 29 ∨ ¬ v 7 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 6 ∨ ¬ v 34 ∨ v 156 ∨ v 120 ∨ v 74 ∨ v 118 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b14 : v 14 := u21x0 (d17496 v h) b154 (neg2 b8) b29 (neg2 b7) b26 (neg2 b5) (neg2 b63) (neg2 b96) b6 (neg2 b34) b156 b120 b74 b118 b71 b153 b189 (neg2 b70) (neg2 b79) b73
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  exact u8x8 (d17414 v h) (neg2 b96) b154 b58 b4 b118 b156 b120 (neg2 b70)

theorem d17498 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 7 ∨ v 26 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 78 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 156 ∨ v 120 ∨ v 74 ∨ v 118 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b77 : v 77 := u5x1 h.g13.c1439 b20 b78 (neg2 b75) b80
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  exact u20x20 (d17497 v h) b154 (neg2 b8) b73 b29 (neg2 b7) b26 (neg2 b5) (neg2 b63) (neg2 b96) b6 (neg2 b34) b156 b120 b74 b118 b71 b153 b189 (neg2 b70) (neg2 b79)

theorem d17499 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 29 ∨ ¬ v 22 ∨ v 69 ∨ v 61 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 246 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 27 ∨ v 57 ∨ v 33 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b62 : v 62 := u11x1 (d17393 v h) (neg2 b96) b69 b61 (neg2 b2) (neg2 b34) b66 b57 b71 b153 b189
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b37 : ¬ v 37 := u4x2 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b38)
  have b39 : ¬ v 39 := u4x1 h.g8.c698 (neg2 b38) (neg2 b62) (neg2 b63)
  have b68 : ¬ v 68 := u5x4 (d12533 v h) b11 b210 b174 b246
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d17500 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 127 ∨ v 235 ∨ ¬ v 5 ∨ ¬ v 63 ∨ v 59 ∨ v 6 ∨ ¬ v 34 ∨ v 74 ∨ v 57 ∨ v 81 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b2 : ¬ v 2 := u17x0 (d17438 v h) (neg2 b5) b95 (neg2 b63) b59 (neg2 b34) b57 b81 b120 (neg2 b107) b101 (neg2 b14) b124 b153 b189 (neg2 b70) b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b58 : ¬ v 58 := u4x2 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b63)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : ¬ v 199 := u5x2 (d9170 v h) b59 b58 b57 (neg2 b158)
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d17501 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 22 ∨ v 69 ∨ v 61 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 246 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 27 ∨ v 57 ∨ v 33 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b29 : v 29 := u20x1 (d17499 v h) b72 (neg2 b22) b69 b61 b26 (neg2 b5) (neg2 b63) (neg2 b96) b246 (neg2 b34) (neg2 b21) b66 (neg2 b27) b57 b33 b71 b153 b189 (neg2 b79)
  exact u4x4 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d17502 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 5 ∨ ¬ v 63 ∨ v 59 ∨ v 6 ∨ ¬ v 34 ∨ v 74 ∨ v 57 ∨ v 81 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b2 : ¬ v 2 := u17x0 (d17438 v h) (neg2 b5) b95 (neg2 b63) b59 (neg2 b34) b57 b81 b120 (neg2 b107) b101 (neg2 b14) b124 b153 b189 (neg2 b70) b18
  have b127 : v 127 := u16x1 (d17500 v h) (neg2 b72) b235 (neg2 b5) (neg2 b63) b59 b6 (neg2 b34) b74 b57 b81 b153 b189 (neg2 b70) b73 b18
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b58 : ¬ v 58 := u4x2 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b63)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b199 : ¬ v 199 := u5x2 (d9170 v h) b59 b58 b57 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d17503 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 26 ∨ v 80 ∨ v 72 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 246 ∨ v 78 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b69 : ¬ v 69 := u22x0 (d17498 v h) (neg2 b7) b26 b80 (neg2 b5) (neg2 b63) (neg2 b96) b78 b6 (neg2 b34) (neg2 b21) b156 b120 b74 b118 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b73
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  exact u19x19 (d17501 v h) b72 (neg2 b22) b69 b61 b26 (neg2 b5) (neg2 b63) (neg2 b96) b246 (neg2 b34) (neg2 b21) b66 (neg2 b27) b57 b33 b71 b153 b189 (neg2 b79)

theorem d17504 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 80 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 78 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 75 ∨ v 57 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b20 : ¬ v 20 := u11x4 (d17471 v h) b7 b80 (neg2 b63) (neg2 b96) b78 (neg2 b21) b66 b57 b153 b189
  exact u3x3 h.g22.c3179 (neg2 b111) (neg2 b75) b20

theorem d17505 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 80 ∨ v 72 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 246 ∨ v 78 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b7 : v 7 := u11x0 (d17504 v h) b80 (neg2 b63) (neg2 b96) b78 (neg2 b21) b66 (neg2 b75) b57 b153 b189
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b61 : v 61 := u24x0 (d17503 v h) b26 b80 b72 (neg2 b5) (neg2 b63) (neg2 b96) b246 b78 b6 (neg2 b34) (neg2 b21) b66 b74 b57 b33 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b73 b18
  have b69 : ¬ v 69 := u22x0 (d17498 v h) (neg2 b7) b26 b80 (neg2 b5) (neg2 b63) (neg2 b96) b78 b6 (neg2 b34) (neg2 b21) b156 b120 b74 b118 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b73
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  have b62 : ¬ v 62 := u4x3 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61)
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d17506 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 156 ∨ v 120 ∨ ¬ v 27 ∨ v 118 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b25 : ¬ v 25 := u13x8 (d16662 v h) (neg2 b26) b153 b189 (neg2 b34) (neg2 b76) b120 b156 (neg2 b27) b18 (neg2 b70) (neg2 b3) b118
  have b32 : v 32 := u5x4 h.g14.c1595 b25 b29 b30 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17507 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 67 ∨ ¬ v 80 ∨ v 26 ∨ ¬ v 5 ∨ v 246 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 75 ∨ ¬ v 76 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b22 : ¬ v 22 := u6x0 (d12974 v h) (neg2 b27) (neg2 b5) (neg2 b19) (neg2 b80) (neg2 b67)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d17508 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 80 ∨ v 26 ∨ v 72 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 246 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b19 : ¬ v 19 := u11x0 (d17507 v h) (neg2 b67) (neg2 b80) b26 (neg2 b5) b246 (neg2 b21) (neg2 b27) (neg2 b75) (neg2 b76) b71
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  exact u19x19 (d17501 v h) b72 (neg2 b22) b69 b61 b26 (neg2 b5) (neg2 b63) (neg2 b96) b246 (neg2 b34) (neg2 b21) b66 (neg2 b27) b57 b33 b71 b153 b189 (neg2 b79)

theorem d17509 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 80 ∨ v 26 ∨ ¬ v 5 ∨ v 246 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 75 ∨ ¬ v 76 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c380 (neg2 b19) (neg2 b27) (neg2 b30)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d17510 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 26 ∨ v 18 ∨ v 72 ∨ ¬ v 5 ∨ ¬ v 63 ∨ ¬ v 96 ∨ v 246 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b61 : v 61 := u25x0 (d17508 v h) (neg2 b80) b26 b72 (neg2 b5) (neg2 b63) (neg2 b96) b246 b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b27) (neg2 b75) b57 b33 (neg2 b76) b71 b153 b189 (neg2 b79) b18
  have b19 : ¬ v 19 := u10x0 (d17509 v h) (neg2 b80) b26 (neg2 b5) b246 (neg2 b21) (neg2 b27) (neg2 b75) (neg2 b76) b71
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  have b62 : ¬ v 62 := u4x3 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61)
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d17511 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u9x0 (d17448 v h) b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b74 : ¬ v 74 := u10x0 (d17465 v h) b33 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b6 : ¬ v 6 := u10x0 (d17473 v h) b33 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b78 : ¬ v 78 := u14x0 (d17488 v h) b156 b120 b115 (neg2 b27) b101 b118 b116 (neg2 b76) b153 b189 (neg2 b70) (neg2 b3) b18
  have b59 : ¬ v 59 := u20x0 (d17493 v h) b78 b6 (neg2 b21) b94 (neg2 b82) b66 (neg2 b27) (neg2 b75) b106 b57 b33 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) (neg2 b3) b18
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b63 : v 63 := u5x3 h.g21.c2906 b59 b73 b74 (neg2 b96)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b5 : v 5 := u18x0 (d17495 v h) b126 b162 (neg2 b63) b198 (neg2 b96) b160 b124 b196 (neg2 b21) (neg2 b82) b66 b74 b57 b33 (neg2 b76) b153 b189
  have b72 : ¬ v 72 := u14x0 (d17502 v h) (neg2 b5) (neg2 b63) b59 b6 (neg2 b34) b74 b57 b81 b153 b189 (neg2 b70) b17 b18
  have b26 : ¬ v 26 := u14x0 (d17506 v h) (neg2 b5) (neg2 b34) b156 b120 (neg2 b27) b118 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) (neg2 b3) b18
  have b80 : v 80 := u23x1 (d17505 v h) b26 b72 (neg2 b5) (neg2 b63) (neg2 b96) b246 b78 b6 (neg2 b34) (neg2 b21) b66 b74 b57 b33 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b73 b18
  exact u24x24 (d17510 v h) (neg2 b80) b26 b18 b72 (neg2 b5) (neg2 b63) (neg2 b96) b246 b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b27) (neg2 b75) b57 b33 (neg2 b76) b71 b153 b189 (neg2 b79)

theorem d17512 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 6 ∨ ¬ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17513 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u6x0 (d17403 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b14 : ¬ v 14 := u6x0 (d17404 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b16 : ¬ v 16 := u6x0 (d17512 v h) (neg2 b6) (neg2 b33) b153 b189 (neg2 b3)
  have b10 : v 10 := u5x1 h.g12.c1263 b8 (neg2 b70) b14 b16
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d17514 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 94 ∨ v 95 ∨ v 58 ∨ v 59 ∨ ¬ v 57 ∨ v 4 ∨ v 228 ∨ v 120 ∨ ¬ v 33 ∨ v 121 ∨ v 229 ∨ v 71 ∨ ¬ v 70 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b93 : ¬ v 93 := u3x1 h.g23.c3233 (neg2 b118) b58
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b62 : v 62 := u5x2 h.g20.c2837 b58 b69 b71 (neg2 b96)
  have b194 : ¬ v 194 := u5x3 (d8157 v h) b58 (neg2 b96) (neg2 b122) b383
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d17516 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 5 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d17518 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 21 ∨ v 115 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 106 ∨ ¬ v 33 ∨ v 116 ∨ ¬ v 76 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b25 : ¬ v 25 := u4x0 h.g6.c506 (neg2 b27) (neg2 b33) (neg2 b35)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d17519 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b36 : ¬ v 36 := u4x1 h.g8.c675 (neg2 b33) (neg2 b57) (neg2 b60)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d17520 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17521 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 5 ∨ v 115 ∨ ¬ v 27 ∨ ¬ v 33 ∨ v 116 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b60 : ¬ v 60 := u7x0 (d17519 v h) (neg2 b57) (neg2 b59) (neg2 b5) (neg2 b33) b153 b189
  have b64 : ¬ v 64 := u7x0 (d17520 v h) (neg2 b57) (neg2 b59) (neg2 b5) (neg2 b33) b153 b189
  have b63 : v 63 := u5x3 h.g21.c2988 b60 b77 b78 b64
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d17522 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 115 ∨ v 101 ∨ ¬ v 33 ∨ v 116 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b25 : v 25 := u4x2 (d17111 v h) b116 b115 (neg2 b78)
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d17523 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 94 ∨ v 57 ∨ ¬ v 59 ∨ v 78 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 21 ∨ ¬ v 82 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b96 : ¬ v 96 := u17x0 (d17487 v h) (neg2 b5) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b75) b57 (neg2 b76) b71 b153 b189 b18
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b80 : v 80 := u21x3 (d17485 v h) (neg2 b95) b78 b26 (neg2 b5) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b27) (neg2 b75) b57 (neg2 b76) b71 b153 b189 b18
  have b118 : v 118 := u21x12 (d17492 v h) b26 (neg2 b80) (neg2 b5) (neg2 b59) b6 (neg2 b34) (neg2 b21) b94 (neg2 b82) b66 (neg2 b27) (neg2 b75) b57 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b18
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17524 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 95 ∨ v 57 ∨ ¬ v 59 ∨ v 78 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 66 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u10x0 (d17484 v h) (neg2 b95) b78 b80 (neg2 b5) (neg2 b59) b66 b57 b153 b189
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  exact u4x4 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60) (neg2 b61)

theorem d17525 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 4 ∨ ¬ v 21 ∨ v 115 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 33 ∨ v 116 ∨ ¬ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u5x0 (d17522 v h) b115 b101 (neg2 b33) b116
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b5 : v 5 := u14x0 (d17518 v h) (neg2 b21) b115 (neg2 b27) (neg2 b75) b160 b124 b196 b106 (neg2 b33) b116 (neg2 b76) b153 b189
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b57 : ¬ v 57 := u9x0 (d17521 v h) (neg2 b59) (neg2 b5) b115 (neg2 b27) (neg2 b33) b116 b153 b189
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b96 : ¬ v 96 := u17x0 (d17487 v h) (neg2 b5) (neg2 b59) b160 b124 b196 b6 (neg2 b34) (neg2 b21) b66 (neg2 b75) b57 (neg2 b76) b71 b153 b189 b18
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b25 : ¬ v 25 := u21x0 (d17523 v h) b94 b57 (neg2 b59) b78 (neg2 b5) b4 (neg2 b21) (neg2 b82) b66 (neg2 b27) (neg2 b75) b6 (neg2 b33) (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b80 : v 80 := u12x0 (d17524 v h) (neg2 b20) b77 (neg2 b95) b57 (neg2 b59) b78 (neg2 b5) (neg2 b21) b66 b153 b189
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b69 : ¬ v 69 := u8x1 (d17479 v h) b19 b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  exact u9x9 (d16746 v h) b69 b26 (neg2 b29) (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71

theorem d17526 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 59 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 76 ∨ v 71 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b78 : ¬ v 78 := u5x0 (d17522 v h) b115 b101 (neg2 b33) b116
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b158 : v 158 := u16x0 (d17514 v h) b94 b95 b58 b59 (neg2 b57) b4 b228 b120 (neg2 b33) b121 b229 b71 (neg2 b70) b17 (neg2 b3)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b80 : v 80 := u10x0 (d16751 v h) (neg2 b85) b6 b78 b74 b77 (neg2 b57) b73 (neg2 b70) (neg2 b3)
  have b29 : ¬ v 29 := u9x2 (d16746 v h) b69 b26 (neg2 b80) (neg2 b21) (neg2 b76) b18 (neg2 b79) b71
  exact u5x5 h.g13.c1576 b25 b29 b66 (neg2 b79) (neg2 b80)

theorem d17528 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 63 ∨ v 57 ∨ v 59 ∨ v 4 ∨ ¬ v 34 ∨ v 156 ∨ v 157 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d17529 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 158 ∨ v 230 ∨ v 4 ∨ v 192 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 33 ∨ v 193 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b194 : v 194 := u5x3 h.g37.c4745 b6 b35 b158 b230
  have b51 : v 51 := u5x3 h.g37.c4751 b6 b35 b158 b230
  have b190 : v 190 := u6x3 (d16896 v h) b4 (neg2 b70) (neg2 b194) b192 b193
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b89 : v 89 := u2x1 h.g28.c3690 (neg2 b190)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d17530 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u9x0 (d17448 v h) b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b33 : v 33 := u9x0 (d17511 v h) b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u6x0 (d17513 v h) (neg2 b33) b153 b189 (neg2 b70) (neg2 b3)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b5 : v 5 := u14x0 (d17518 v h) (neg2 b21) b115 (neg2 b27) (neg2 b75) b160 b124 b196 b106 (neg2 b33) b116 (neg2 b76) b153 b189
  have b59 : ¬ v 59 := u16x0 (d17525 v h) b4 (neg2 b21) b115 (neg2 b27) (neg2 b75) b6 (neg2 b33) b116 (neg2 b76) b71 b153 b189 (neg2 b70) (neg2 b79) b18
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b57 : ¬ v 57 := u12x0 (d17526 v h) b59 (neg2 b5) b6 (neg2 b33) (neg2 b76) b71 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b63 : v 63 := u5x3 h.g21.c2906 b59 b73 b74 (neg2 b96)
  have b158 : ¬ v 158 := u13x0 (d17528 v h) (neg2 b63) b57 b59 b4 (neg2 b34) b156 b157 b153 b189 (neg2 b70) b17 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b194 : v 194 := u5x3 h.g37.c4745 b6 b35 b158 b230
  have b383 : v 383 := u5x4 (d8157 v h) b58 (neg2 b96) (neg2 b122) (neg2 b194)
  exact u3x3 h.g56.c7443 (neg2 b383) (neg2 b163) b59

theorem d17531 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 59 ∨ v 66 ∨ ¬ v 106 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 71 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b63 : v 63 := u13x1 (d16768 v h) (neg2 b8) (neg2 b59) b96 b68 (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  exact u4x4 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59) (neg2 b63)

theorem d17532 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 69 ∨ v 66 ∨ v 75 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 71 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b27 : ¬ v 27 := u12x0 (d17531 v h) (neg2 b59) b66 (neg2 b106) (neg2 b35) (neg2 b6) b33 (neg2 b71) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b25 : ¬ v 25 := u8x2 (d16757 v h) b75 (neg2 b30) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59) (neg2 b63)

theorem d17533 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 49 ∨ ¬ v 57 ∨ ¬ v 62 ∨ v 59 ∨ v 154 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 66 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u8x0 (d16684 v h) (neg2 b116) (neg2 b62) b75 (neg2 b6) (neg2 b57) b73 (neg2 b3)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b61 : v 61 := u5x4 h.g40.c5235 b10 b37 b158 b194
  exact u4x4 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61) (neg2 b62)

theorem d17534 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 59 ∨ v 154 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 75 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b58 : ¬ v 58 := u4x2 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b62)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x0 (d16686 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b27 : ¬ v 27 := u19x0 (d17533 v h) b49 (neg2 b57) (neg2 b62) b59 b154 (neg2 b69) (neg2 b2) b66 (neg2 b11) b75 (neg2 b35) (neg2 b6) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b234 : v 234 := u4x3 (d17272 v h) b5 (neg2 b235) b233
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b80 : ¬ v 80 := u3x1 h.g31.c3983 (neg2 b234) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  exact u8x8 (d17414 v h) (neg2 b96) b154 b58 b4 b118 b156 b120 (neg2 b70)

theorem d17535 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 57 ∨ v 226 ∨ v 59 ∨ v 66 ∨ ¬ v 106 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  have b34 : ¬ v 34 := u17x4 (d16800 v h) (neg2 b2) b59 (neg2 b27) b25 b153 b189 b80 (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d17536 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b59 : ¬ v 59 := u13x0 (d17532 v h) (neg2 b69) b66 b75 (neg2 b35) b76 (neg2 b6) b33 (neg2 b71) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b58 : ¬ v 58 := u4x2 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b62)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b57 : ¬ v 57 := u16x0 (d17534 v h) b59 b154 (neg2 b69) (neg2 b2) b75 b5 b76 (neg2 b6) b118 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b27 : ¬ v 27 := u17x0 (d17535 v h) b57 b226 b59 b66 (neg2 b106) (neg2 b35) b76 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b25 : ¬ v 25 := u8x2 (d16757 v h) b75 (neg2 b30) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b61 : ¬ v 61 := u4x2 h.g7.c611 (neg2 b29) (neg2 b30) (neg2 b62)
  exact u5x5 h.g20.c2794 b57 b61 b66 (neg2 b95) b68

theorem d17537 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 71 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  exact u12x12 (d17531 v h) (neg2 b27) (neg2 b59) b66 (neg2 b106) (neg2 b35) (neg2 b6) b33 (neg2 b71) (neg2 b70) (neg2 b79) b17 (neg2 b3)

theorem d17538 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 106 ∨ v 25 ∨ ¬ v 27 ∨ v 57 ∨ ¬ v 59 ∨ v 115 ∨ v 5 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b82 : ¬ v 82 := u12x3 (d17466 v h) b5 (neg2 b59) b25 b66 (neg2 b27) b106 b57 b33 b153 b189 (neg2 b79)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  exact u8x8 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 (neg2 b35) b66 (neg2 b27)

theorem d17539 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 59 ∨ v 115 ∨ v 5 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u12x0 (d17537 v h) (neg2 b27) (neg2 b59) (neg2 b35) b5 (neg2 b6) b33 (neg2 b71) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b66 : v 66 := u14x0 (d17538 v h) b106 b25 (neg2 b27) b57 (neg2 b59) b115 b5 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b116 : v 116 := u3x1 (d16321 v h) (neg2 b66) b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b94 : ¬ v 94 := u10x0 (d17406 v h) b67 (neg2 b35) (neg2 b59) b68 (neg2 b2) b57 b101 b153 b189
  have b38 : ¬ v 38 := u9x0 (d16774 v h) (neg2 b35) b67 b68 (neg2 b59) (neg2 b27) b25 b57 (neg2 b79)
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b37 : v 37 := u5x1 h.g15.c1835 b33 b38 b67 (neg2 b84)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b78 : v 78 := u5x2 h.g21.c2983 b60 b77 (neg2 b95) b80
  exact u5x5 h.g14.c1581 b25 b29 (neg2 b78) b67 b68

theorem d17540 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 80 ∨ v 60 ∨ v 68 ∨ v 66 ∨ ¬ v 101 ∨ v 78 ∨ ¬ v 30 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 35 ∨ v 5 ∨ v 76 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  have b77 : v 77 := u5x1 h.g21.c2983 b60 b78 (neg2 b95) b80
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  exact u4x4 (d7892 v h) b76 (neg2 b67) b11 b5

theorem d17541 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 36 ∨ v 60 ∨ v 96 ∨ v 68 ∨ ¬ v 84 ∨ v 66 ∨ ¬ v 101 ∨ v 78 ∨ ¬ v 30 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 35 ∨ v 5 ∨ v 76 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u14x0 (d17540 v h) b80 b60 b68 b66 (neg2 b101) b78 (neg2 b30) b57 (neg2 b59) (neg2 b35) b5 b76 b33
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b67 : v 67 := u9x0 (d12444 v h) b33 b68 (neg2 b84) b57 (neg2 b35) b66 (neg2 b59) (neg2 b94)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2012 b36 b77 b78 (neg2 b84)
  exact u4x4 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59) (neg2 b63)

theorem d17542 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b75 : v 75 := u12x0 (d17536 v h) b5 b76 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b27 : ¬ v 27 := u13x0 (d17539 v h) (neg2 b59) b115 b5 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b80 : v 80 := u16x0 (d17541 v h) b36 b60 b96 b68 (neg2 b84) b66 (neg2 b101) b78 (neg2 b30) b57 (neg2 b59) (neg2 b35) b5 b76 b33
  have b25 : ¬ v 25 := u13x0 (d16809 v h) b153 b189 (neg2 b80) (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b118
  exact u3x3 h.g23.c3221 (neg2 b116) (neg2 b80) b25

theorem d17543 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 75 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d17544 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 154 ∨ v 66 ∨ ¬ v 63 ∨ v 67 ∨ v 101 ∨ v 25 ∨ ¬ v 27 ∨ v 156 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b2 : ¬ v 2 := u10x0 (d17436 v h) b5 (neg2 b63) (neg2 b34) b74 b76 b153 b189 b73 b18
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b80 : ¬ v 80 := u7x1 (d15391 v h) b4 (neg2 b70) b118 (neg2 b79) b26 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b29 : v 29 := u5x1 h.g13.c1578 b25 b66 b31 b68
  exact u8x8 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 (neg2 b35) b66 (neg2 b27)

theorem d17545 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 66 ∨ v 67 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  exact u8x8 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 (neg2 b35) b66 (neg2 b27)

theorem d17546 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 63 ∨ v 67 ∨ v 101 ∨ v 25 ∨ ¬ v 27 ∨ v 156 ∨ v 115 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b68 : v 68 := u9x0 (d17545 v h) b66 b67 b25 (neg2 b27) (neg2 b35) (neg2 b6) (neg2 b70) (neg2 b79)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b2 : ¬ v 2 := u10x0 (d17436 v h) b5 (neg2 b63) (neg2 b34) b74 b76 b153 b189 b73 b18
  have b154 : v 154 := u20x1 (d17544 v h) (neg2 b34) b66 (neg2 b63) b67 b101 b25 (neg2 b27) b156 b5 b76 (neg2 b6) b118 (neg2 b71) b153 b189 (neg2 b70) (neg2 b79) b73 b18
  exact u2x2 (d7946 v h) (neg2 b154) b2

theorem d17547 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 59 ∨ ¬ v 75 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u12x0 (d17543 v h) b25 (neg2 b27) (neg2 b75) b5 (neg2 b6) (neg2 b71) b153 b189 (neg2 b70) (neg2 b79) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b66 : v 66 := u19x0 (d17546 v h) (neg2 b63) b67 b101 b25 (neg2 b27) b156 b115 b5 b76 (neg2 b6) b118 (neg2 b71) b153 b189 (neg2 b70) (neg2 b79) b73 b18
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b116 : v 116 := u3x1 (d16321 v h) (neg2 b66) b115
  have b34 : ¬ v 34 := u10x3 (d17436 v h) (neg2 b2) b5 (neg2 b63) b74 b76 b153 b189 b73 b18
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b57 : v 57 := u9x4 (d17446 v h) b34 b95 (neg2 b63) (neg2 b13) b115 b101 b153 b189
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b41 : ¬ v 41 := u7x0 (d16713 v h) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b96 : ¬ v 96 := u8x0 (d17414 v h) b154 b58 b4 b118 b156 b120 (neg2 b70)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b55 : ¬ v 55 := u4x1 h.g9.c762 (neg2 b49) (neg2 b57) (neg2 b63)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17548 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 4 ∨ v 68 ∨ v 154 ∨ ¬ v 2 ∨ v 66 ∨ ¬ v 21 ∨ ¬ v 30 ∨ v 27 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b26 : v 26 := u7x5 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b154
  have b19 : v 19 := u7x5 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b5
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b67 : v 67 := u7x3 (d13130 v h) (neg2 b19) b68 (neg2 b21) (neg2 b6) b5 b66
  exact u4x4 (d7892 v h) b76 (neg2 b67) b11 b5

theorem d17549 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 80 ∨ v 94 ∨ v 66 ∨ ¬ v 116 ∨ ¬ v 21 ∨ ¬ v 30 ∨ ¬ v 74 ∨ v 233 ∨ v 59 ∨ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 71 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b57 : ¬ v 57 := u10x3 (d16661 v h) (neg2 b6) b80 (neg2 b25) b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  have b22 : ¬ v 22 := u4x1 h.g6.c499 (neg2 b21) (neg2 b61) (neg2 b62)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : v 311 := u5x3 (d16971 v h) b248 b310 (neg2 b74) b309
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b163 : v 163 := u5x2 h.g42.c5588 b22 b127 (neg2 b212) b235
  have b46 : v 46 := u5x2 h.g42.c5606 b22 b127 (neg2 b212) b235
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b356 : v 356 := u4x2 (d17337 v h) b57 (neg2 b95) b355
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  exact u3x3 h.g53.c7219 (neg2 b356) (neg2 b199) b59

theorem d17550 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b75 : v 75 := u12x0 (d17536 v h) b5 b76 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b59 : ¬ v 59 := u12x0 (d17542 v h) b5 b76 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b27 : ¬ v 27 := u14x0 (d17547 v h) b59 (neg2 b75) b5 b76 (neg2 b6) b118 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b80 : ¬ v 80 := u15x0 (d17548 v h) b4 b68 b154 (neg2 b2) b66 (neg2 b21) (neg2 b30) b27 b5 b76 (neg2 b6) b118 (neg2 b70) (neg2 b79)
  have b25 : ¬ v 25 := u20x0 (d17549 v h) b80 b94 b66 (neg2 b116) (neg2 b21) (neg2 b30) (neg2 b74) b233 b59 b5 b76 (neg2 b6) b33 (neg2 b71) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b175 : ¬ v 175 := u3x0 h.g27.c3603 (neg2 b84) b38
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b176 : ¬ v 176 := u5x2 (d17195 v h) b12 (neg2 b69) b175 b174
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  exact u5x5 (d16971 v h) b248 b310 (neg2 b74) b311 b309

theorem d17551 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 115 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 81 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b16 : ¬ v 16 := u8x0 (d13048 v h) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b256 : ¬ v 256 := u5x2 (d17317 v h) b16 (neg2 b69) b254 b255
  exact u8x8 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183 b16

theorem d17552 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 116 ∨ v 74 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b80 : v 80 := u7x0 (d17468 v h) (neg2 b5) (neg2 b59) b78 b77 (neg2 b6) (neg2 b70)
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b64 : v 64 := u11x0 (d17391 v h) b61 (neg2 b59) b214 b178 (neg2 b107) b250 (neg2 b27) b66 (neg2 b80) b57
  have b32 : ¬ v 32 := u4x1 h.g7.c606 (neg2 b27) (neg2 b59) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d17553 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 95 ∨ ¬ v 63 ∨ ¬ v 34 ∨ v 78 ∨ v 156 ∨ v 120 ∨ v 101 ∨ v 74 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b2 : ¬ v 2 := u10x0 (d16709 v h) (neg2 b39) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b96 : ¬ v 96 := u8x0 (d17414 v h) b154 b58 b4 b118 b156 b120 (neg2 b70)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b41 : ¬ v 41 := u7x0 (d16713 v h) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b49 : ¬ v 49 := u4x0 h.g9.c762 (neg2 b55) (neg2 b57) (neg2 b63)
  exact u4x4 (d8044 v h) b240 b25 b49 b41

theorem d17554 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 156 ∨ v 120 ∨ v 101 ∨ v 74 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 118 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b59 : ¬ v 59 := u11x0 (d17552 v h) b116 b74 (neg2 b27) (neg2 b5) b76 (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b80 : v 80 := u20x0 (d17553 v h) b95 (neg2 b63) (neg2 b34) b78 b156 b120 b101 b74 (neg2 b27) (neg2 b5) b76 (neg2 b6) b118 (neg2 b71) b153 b189 (neg2 b70) b73 (neg2 b3)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b14 : ¬ v 14 := u14x7 (d17441 v h) (neg2 b5) (neg2 b34) (neg2 b29) (neg2 b80) b118 (neg2 b27) b74 b76 b153 b189 (neg2 b70) (neg2 b79) b73
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c528 (neg2 b29) (neg2 b37) (neg2 b39)
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b2 : ¬ v 2 := u4x0 h.g1.c96 (neg2 b13) (neg2 b34) (neg2 b39)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d17555 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 68 ∨ v 101 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 153 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u6x1 (d16722 v h) (neg2 b26) b153 b189 (neg2 b27) (neg2 b29)
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d17556 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 6 ∨ v 81 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b74 : ¬ v 74 := u12x0 (d17551 v h) b115 b25 (neg2 b5) (neg2 b6) b81 (neg2 b71) b153 b189 (neg2 b70) b17 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b116 : v 116 := u17x0 (d17554 v h) b156 b120 b101 b74 (neg2 b27) (neg2 b5) b76 (neg2 b6) b118 (neg2 b71) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b78 : ¬ v 78 := u9x0 (d17555 v h) b68 b101 b25 (neg2 b27) (neg2 b5) b153 b189 (neg2 b79)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b34 : ¬ v 34 := u20x3 (d17553 v h) b80 b95 (neg2 b63) b78 b156 b120 b101 b74 (neg2 b27) (neg2 b5) b76 (neg2 b6) b118 (neg2 b71) b153 b189 (neg2 b70) b73 (neg2 b3)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b57 : v 57 := u9x4 (d17446 v h) b34 b95 (neg2 b63) (neg2 b13) b115 b101 b153 b189
  have b50 : ¬ v 50 := u4x2 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b55)
  have b52 : ¬ v 52 := u4x2 h.g7.c665 (neg2 b36) (neg2 b39) (neg2 b55)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b41 : ¬ v 41 := u7x0 (d16713 v h) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b49 : ¬ v 49 := u4x0 h.g9.c762 (neg2 b55) (neg2 b57) (neg2 b63)
  have b168 : v 168 := u5x2 h.g36.c4590 b26 b34 b50 b58
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  exact u4x4 (d9115 v h) b52 (neg2 b168) (neg2 b240) b49

theorem d17557 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : v 5 := u11x0 (d17550 v h) b76 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b27 : ¬ v 27 := u12x0 (d17556 v h) (neg2 b5) b76 (neg2 b6) b81 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u5x2 h.g14.c1692 b27 b73 (neg2 b79) b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b16 : ¬ v 16 := u8x0 (d13048 v h) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  have b256 : ¬ v 256 := u5x2 (d17317 v h) b16 (neg2 b69) b254 b255
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  exact u8x8 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183 b16

theorem d17558 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 5 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u10x0 (d17557 v h) (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b74 : ¬ v 74 := u4x3 (d16438 v h) (neg2 b76) b115 b17
  have b59 : ¬ v 59 := u13x1 (d17539 v h) (neg2 b27) b115 b5 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b68 : v 68 := u9x0 (d17545 v h) b66 b67 b25 (neg2 b27) (neg2 b35) (neg2 b6) (neg2 b70) (neg2 b79)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b51 : ¬ v 51 := u4x3 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b56 : v 56 := u5x4 h.g19.c2582 b51 b73 b74 b55
  have b40 : ¬ v 40 := u4x1 h.g7.c657 (neg2 b34) (neg2 b50) (neg2 b56)
  have b15 : ¬ v 15 := u4x1 h.g1.c153 (neg2 b2) (neg2 b50) (neg2 b56)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17559 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u10x0 (d17557 v h) (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b27 : ¬ v 27 := u11x0 (d17558 v h) b5 (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b19 : v 19 := u6x0 (d17454 v h) b198 b5 b27 (neg2 b76) (neg2 b79)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b68 : v 68 := u7x1 (d13130 v h) (neg2 b19) (neg2 b21) b67 (neg2 b6) b5 b66
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b80 : v 80 := u5x4 h.g17.c2062 b36 b37 b78 (neg2 b83)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  exact u5x5 h.g14.c1702 b27 b73 b30 (neg2 b79) (neg2 b80)

theorem d17560 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 116 ∨ ¬ v 6 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b80 : v 80 := u7x0 (d17468 v h) (neg2 b5) (neg2 b59) b78 b77 (neg2 b6) (neg2 b70)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : v 7 := u7x6 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b16 : v 16 := u5x4 h.g12.c1251 b8 b10 b78 (neg2 b71)
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b64 : ¬ v 64 := u4x3 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b95 : ¬ v 95 := u5x3 h.g21.c2985 b60 b77 b78 b64
  have b96 : ¬ v 96 := u3x1 h.g23.c3191 (neg2 b112) b60
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d17561 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 255 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 120 ∨ ¬ v 34 ∨ ¬ v 107 ∨ v 66 ∨ v 78 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 121 ∨ ¬ v 6 ∨ v 81 ∨ ¬ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b16 : ¬ v 16 := u8x0 (d13048 v h) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b32 : v 32 := u5x4 h.g13.c1577 b25 b29 b66 (neg2 b79)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d17562 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 76 ∨ ¬ v 6 ∨ v 81 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b74 : ¬ v 74 := u4x3 (d16438 v h) (neg2 b76) b115 b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b26 : ¬ v 26 := u14x0 (d17506 v h) (neg2 b5) (neg2 b34) b156 b120 (neg2 b27) b118 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) (neg2 b3) b18
  have b59 : ¬ v 59 := u13x0 (d17560 v h) (neg2 b20) (neg2 b21) (neg2 b27) (neg2 b5) b116 (neg2 b6) (neg2 b71) b153 b189 (neg2 b70) (neg2 b79) (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b80 : v 80 := u20x0 (d17561 v h) b255 (neg2 b20) (neg2 b21) b120 (neg2 b34) (neg2 b107) b66 b78 b25 (neg2 b27) (neg2 b5) b121 (neg2 b6) b81 (neg2 b71) b153 b189 (neg2 b70) (neg2 b79)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : v 7 := u7x6 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b16 : v 16 := u5x4 h.g12.c1251 b8 b10 b78 (neg2 b71)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c265 (neg2 b16) (neg2 b34) (neg2 b40)
  have b69 : ¬ v 69 := u7x1 (d16747 v h) b4 b26 (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  exact u4x4 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d17563 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 33 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u10x0 (d17557 v h) (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b5 : v 5 := u10x0 (d17559 v h) (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b27 : ¬ v 27 := u12x0 (d17562 v h) (neg2 b5) (neg2 b76) (neg2 b6) b81 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d17564 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 71 ∨ ¬ v 70 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d17565 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b71 : v 71 := u8x0 (d17530 v h) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  exact u9x9 (d17563 v h) (neg2 b6) b33 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18

theorem d17566 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 151 ∨ v 115 ∨ v 25 ∨ v 33 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : ¬ v 82 := u5x1 (d17167 v h) b33 (neg2 b153) b152 b151
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d17567 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 71 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b76 : v 76 := u10x2 (d16808 v h) b80 (neg2 b6) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17167 v h) b33 (neg2 b82) (neg2 b153) b152 b151

theorem d17568 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : v 25 := u10x0 (d17567 v h) b71 b33 (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b76 : v 76 := u9x3 (d16805 v h) (neg2 b25) (neg2 b153) (neg2 b6) b57 b17 (neg2 b79) (neg2 b3) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g25.c3446 (neg2 b151) (neg2 b83) b33

theorem d17569 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 151 ∨ v 115 ∨ v 33 ∨ ¬ v 153 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g25.c3454 (neg2 b152) (neg2 b84) b33

theorem d17570 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 8 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b240 : v 240 := u4x1 (d8035 v h) b25 (neg2 b153) b49
  exact u4x4 (d9769 v h) (neg2 b153) (neg2 b240) b52 b49

theorem d17571 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 91 ∨ v 51 ∨ ¬ v 153 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b235 : v 235 := u4x2 (d8008 v h) (neg2 b153) b17 b49
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b92 : ¬ v 92 := u5x3 (d17099 v h) (neg2 b235) b51 b380 b379
  have b90 : ¬ v 90 := u5x2 (d17001 v h) (neg2 b235) b51 b324 b323
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d17572 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 51 ∨ v 74 ∨ v 80 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b49 : v 49 := u5x0 (d17571 v h) b91 b51 (neg2 b153) b17
  have b57 : v 57 := u10x4 (d16806 v h) (neg2 b153) b80 (neg2 b6) b76 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d17573 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 71 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b74 : ¬ v 74 := u6x0 (d17569 v h) b151 b115 b33 (neg2 b153) b17
  have b51 : ¬ v 51 := u6x0 (d17570 v h) (neg2 b8) b25 (neg2 b6) (neg2 b153) (neg2 b3)
  have b76 : v 76 := u11x0 (d17572 v h) b51 b74 b80 b33 (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17167 v h) b33 (neg2 b82) (neg2 b153) b152 b151

theorem d17574 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 153 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u6x6 (d17569 v h) (neg2 b74) b151 b115 b33 (neg2 b153) b17

theorem d17575 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b75 : ¬ v 75 := u5x0 (d17574 v h) (neg2 b74) b33 (neg2 b153) b17
  have b57 : v 57 := u9x4 (d16805 v h) (neg2 b25) (neg2 b153) (neg2 b6) b76 b17 (neg2 b79) (neg2 b3) b33
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u8x8 (d16652 v h) b76 b75 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)

theorem d17576 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b71 : v 71 := u9x0 (d17568 v h) b33 (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b25 : v 25 := u9x0 (d17573 v h) (neg2 b71) b33 (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u8x0 (d17575 v h) (neg2 b25) b33 (neg2 b6) (neg2 b153) (neg2 b79) b17 (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g25.c3446 (neg2 b151) (neg2 b83) b33

theorem d17577 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 101 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4685 b35 b43 (neg2 b199) b225
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b78 : v 78 := u7x3 (d17468 v h) b80 (neg2 b5) (neg2 b59) b77 (neg2 b6) (neg2 b70)
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b75 : v 75 := u6x4 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 (neg2 b33)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  exact u5x5 (d17225 v h) b89 b196 (neg2 b199) b198 b197

theorem d17578 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 76 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b33 : v 33 := u8x0 (d17576 v h) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4685 b35 b43 (neg2 b199) b225
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b59 : ¬ v 59 := u14x0 (d17577 v h) (neg2 b21) (neg2 b34) (neg2 b101) (neg2 b74) b76 (neg2 b27) (neg2 b33) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b75 : v 75 := u6x4 (d14789 v h) (neg2 b41) (neg2 b57) b73 b76 (neg2 b33)
  have b96 : ¬ v 96 := u11x3 (d14801 v h) (neg2 b3) (neg2 b6) (neg2 b57) b80 (neg2 b84) b76 (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d17579 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u8x0 (d17576 v h) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u11x0 (d17578 v h) b76 b71 (neg2 b27) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17580 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 151 ∨ v 115 ∨ ¬ v 33 ∨ ¬ v 153 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b74 : ¬ v 74 := u4x3 (d16438 v h) (neg2 b76) b115 b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d17581 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 71 ∨ v 151 ∨ v 115 ∨ v 25 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b7 : v 7 := u5x0 h.g38.c4926 b36 b44 b189 b225
  have b5 : v 5 := u5x0 h.g36.c4685 b35 b43 (neg2 b199) b225
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d17582 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : v 153 := u7x0 (d17565 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b33 : v 33 := u8x0 (d17576 v h) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b76 : ¬ v 76 := u7x0 (d17580 v h) b151 b115 (neg2 b33) (neg2 b153) b17 b18
  have b71 : v 71 := u10x1 (d17579 v h) b76 (neg2 b27) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b74 : ¬ v 74 := u12x0 (d17581 v h) (neg2 b71) b151 b115 b25 (neg2 b33) (neg2 b6) (neg2 b153) b189 (neg2 b70) b17 (neg2 b3)
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17583 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 27 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b5 : v 5 := u6x0 (d16831 v h) b35 b27 b25 (neg2 b33) (neg2 b79)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : v 43 := u5x2 h.g38.c4849 b27 b35 (neg2 b199) b59
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d17584 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b153 : v 153 := u7x0 (d17565 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u8x0 (d17576 v h) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b27 : ¬ v 27 := u8x0 (d17582 v h) (neg2 b6) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b25 : v 25 := u9x0 (d17583 v h) b27 (neg2 b33) (neg2 b6) (neg2 b153) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d17585 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ ¬ v 51 ∨ ¬ v 204 ∨ v 80 ∨ v 55 ∨ v 25 ∨ v 355 ∨ v 383 ∨ ¬ v 59 ∨ v 57 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b60 : v 60 := u6x4 (d10187 v h) b57 b94 b383 b355 (neg2 b204)
  exact u4x4 h.g9.c770 (neg2 b51) (neg2 b52) (neg2 b59) (neg2 b60)

theorem d17586 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 57 ∨ v 33 ∨ ¬ v 27 ∨ v 74 ∨ v 6 ∨ ¬ v 153 ∨ ¬ v 70 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b25 : ¬ v 25 := u8x0 (d17422 v h) b57 (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b204 : v 204 := u4x1 (d8031 v h) b25 (neg2 b153) b57
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b116 : v 116 := u11x0 (d17585 v h) (neg2 b51) (neg2 b204) b80 b55 b25 b355 b383 (neg2 b59) b57 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b78 : ¬ v 78 := u5x1 (d17164 v h) b25 (neg2 b153) b152 b151
  have b94 : ¬ v 94 := u5x0 (d17166 v h) b57 (neg2 b153) b152 b151
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b60 : v 60 := u6x4 (d10187 v h) b57 b94 b383 b355 (neg2 b204)
  exact u4x4 h.g9.c770 (neg2 b51) (neg2 b52) (neg2 b59) (neg2 b60)

theorem d17587 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u7x0 (d17584 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b153 : v 153 := u7x0 (d17565 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b76 : v 76 := u10x0 (d17586 v h) b57 b33 (neg2 b27) b74 b6 (neg2 b153) (neg2 b70) b17 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17167 v h) b33 (neg2 b82) (neg2 b153) b152 b151

theorem d17588 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b153 : v 153 := u7x0 (d17565 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u7x0 (d17584 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b33 : v 33 := u7x0 (d17587 v h) b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b76 : ¬ v 76 := u7x0 (d17580 v h) b151 b115 (neg2 b33) (neg2 b153) b17 b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17589 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 187 ∨ v 115 ∨ v 33 ∨ ¬ v 189 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d17590 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 187 ∨ v 115 ∨ v 25 ∨ v 33 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : ¬ v 82 := u5x1 (d17221 v h) b33 b188 b187 (neg2 b189)
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d17591 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b74 : ¬ v 74 := u6x0 (d17589 v h) b187 b115 b33 (neg2 b189) b17
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  have b71 : v 71 := u10x7 (d16808 v h) b80 (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b41 : v 41 := u6x1 (d16717 v h) (neg2 b189) b28 b25 b17 (neg2 b79)
  exact u7x7 (d16713 v h) (neg2 b41) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)

theorem d17592 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b57 : v 57 := u9x4 (d16807 v h) (neg2 b25) (neg2 b189) (neg2 b6) b76 b17 (neg2 b79) (neg2 b3) b33
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u8x8 (d16652 v h) b76 b75 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)

theorem d17593 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17591 v h) b76 b33 (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b115 : ¬ v 115 := u9x0 (d17592 v h) b27 b76 b33 (neg2 b6) (neg2 b189) (neg2 b79) b17 (neg2 b3)
  have b187 : v 187 := u6x1 (d17589 v h) (neg2 b74) b115 b33 (neg2 b189) b17
  have b25 : v 25 := u3x2 h.g28.c3677 (neg2 b187) (neg2 b79)
  have b75 : ¬ v 75 := u3x1 h.g28.c3676 (neg2 b187) b17
  have b57 : v 57 := u9x4 (d16807 v h) (neg2 b25) (neg2 b189) (neg2 b6) b76 b17 (neg2 b79) (neg2 b3) b33
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u8x8 (d16652 v h) b76 b75 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)

theorem d17594 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 188 ∨ v 116 ∨ v 33 ∨ ¬ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17221 v h) b33 (neg2 b82) b188 b187 (neg2 b189)

theorem d17595 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u8x0 (d17593 v h) b33 (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b25 : v 25 := u6x0 (d17594 v h) b188 b116 b33 (neg2 b189) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3678 (neg2 b187) (neg2 b83) b33

theorem d17596 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 194 ∨ v 230 ∨ ¬ v 50 ∨ ¬ v 49 ∨ v 80 ∨ ¬ v 84 ∨ ¬ v 106 ∨ ¬ v 101 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 158 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b75 : v 75 := u8x0 (d17398 v h) (neg2 b84) b59 (neg2 b57) b35 (neg2 b33) b76 b73
  have b96 : ¬ v 96 := u11x3 (d14801 v h) (neg2 b3) (neg2 b6) (neg2 b57) b80 (neg2 b84) b76 (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d17597 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 76 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u7x0 (d17595 v h) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b5 : v 5 := u5x0 h.g36.c4670 b35 b153 b51 b225
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b57 : ¬ v 57 := u16x0 (d17596 v h) b194 b230 (neg2 b50) (neg2 b49) b80 (neg2 b84) (neg2 b106) (neg2 b101) (neg2 b74) b76 (neg2 b33) (neg2 b6) b158 b73 (neg2 b3)
  have b41 : v 41 := u4x2 (d8043 v h) b25 b57 (neg2 b189)
  have b8 : ¬ v 8 := u6x2 (d9847 v h) b57 (neg2 b189) (neg2 b168) (neg2 b6) (neg2 b163)
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  exact u5x5 h.g11.c1207 b8 b77 (neg2 b70) b14 b80

theorem d17598 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b33 : v 33 := u7x0 (d17595 v h) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u9x0 (d17597 v h) b76 (neg2 b27) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b41 : v 41 := u4x2 (d8043 v h) b25 b57 (neg2 b189)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d17599 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u7x0 (d17595 v h) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b76 : v 76 := u8x0 (d17598 v h) (neg2 b27) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b74 : ¬ v 74 := u4x3 (d16438 v h) (neg2 b76) b115 b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d17600 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 270 ∨ v 272 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  exact u4x4 (d17376 v h) b25 b271 b272 b270

theorem d17601 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u7x0 (d17595 v h) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b27 : ¬ v 27 := u7x0 (d17599 v h) (neg2 b6) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : v 25 := u4x0 (d17600 v h) b270 b272 (neg2 b189)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b5 : v 5 := u8x0 (d11698 v h) b197 b161 (neg2 b74) b17 b35 b57 (neg2 b76)
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b26 : v 26 := u3x2 h.g23.c3246 (neg2 b120) (neg2 b79)
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d17602 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ ¬ v 20 ∨ ¬ v 43 ∨ v 80 ∨ v 47 ∨ v 25 ∨ v 57 ∨ v 33 ∨ v 115 ∨ ¬ v 75 ∨ ¬ v 163 ∨ v 339 ∨ ¬ v 189 ∨ ¬ v 79 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b188 : v 188 := u6x1 (d17594 v h) b25 b116 b33 (neg2 b189) (neg2 b79)
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b96 : ¬ v 96 := u3x1 h.g28.c3688 (neg2 b188) b57
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d17603 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 57 ∨ v 33 ∨ v 74 ∨ v 6 ∨ ¬ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b25 : ¬ v 25 := u8x0 (d17422 v h) b57 (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  have b168 : v 168 := u4x0 (d8025 v h) b25 (neg2 b189) b57
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b116 : v 116 := u15x0 (d17602 v h) (neg2 b20) (neg2 b43) b80 b47 b25 b57 b33 b115 (neg2 b75) (neg2 b163) b339 (neg2 b189) (neg2 b79) b337
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b78 : ¬ v 78 := u5x1 (d17223 v h) b25 b188 b187 (neg2 b189)
  have b94 : ¬ v 94 := u5x0 (d17222 v h) b57 b188 b187 (neg2 b189)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d17604 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u6x0 (d17601 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b76 : v 76 := u10x0 (d17603 v h) b57 b33 b74 b6 (neg2 b189) (neg2 b70) (neg2 b79) b17 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17221 v h) b33 (neg2 b82) b188 b187 (neg2 b189)

theorem d17605 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 33 ∨ v 74 ∨ v 6 ∨ ¬ v 189 ∨ ¬ v 70 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b41 : v 41 := u4x2 (d8043 v h) b25 b57 (neg2 b189)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d17606 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b189 : v 189 := u6x0 (d17588 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u6x0 (d17601 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b33 : v 33 := u6x0 (d17604 v h) (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b76 : v 76 := u8x0 (d17605 v h) (neg2 b33) b74 b6 (neg2 b189) (neg2 b70) b73 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d17607 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 35 ∨ v 80 ∨ v 68 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b5 : ¬ v 5 := u6x2 (d12346 v h) b80 b77 (neg2 b6) (neg2 b35) b78
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d17608 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 49 ∨ v 8 ∨ v 132 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  exact u5x5 h.g42.c5692 b30 b132 b46 b54 b62

theorem d17609 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 22 ∨ ¬ v 12 ∨ v 160 ∨ v 8 ∨ v 132 ∨ v 127 ∨ v 161 ∨ ¬ v 57 ∨ ¬ v 116 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b41 : ¬ v 41 := u11x0 (d17608 v h) (neg2 b49) b8 b132 (neg2 b57) b80 (neg2 b27) b76 (neg2 b6) b73 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  exact u5x5 h.g42.c5593 b22 b127 b163 b54 b62

theorem d17610 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 57 ∨ v 153 ∨ ¬ v 116 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ v 70 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b34 : v 34 := u5x0 h.g16.c1898 b37 b70 b71 (neg2 b84)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b67 : v 67 := u8x5 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b66 (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b49 : ¬ v 49 := u15x0 (d17609 v h) b22 (neg2 b12) b160 b8 b132 b127 b161 (neg2 b57) (neg2 b116) (neg2 b27) b76 (neg2 b6) b73 (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b42 : v 42 := u5x2 h.g35.c4467 b18 b127 b199 b58
  have b46 : v 46 := u5x2 h.g42.c5659 b22 b38 b199 b62
  exact u4x4 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42) (neg2 b46)

theorem d17612 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 4 ∨ v 162 ∨ ¬ v 75 ∨ v 26 ∨ ¬ v 116 ∨ ¬ v 27 ∨ v 118 ∨ v 154 ∨ v 70 ∨ ¬ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d17613 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 43 ∨ ¬ v 41 ∨ v 59 ∨ ¬ v 57 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d17614 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 57 ∨ v 80 ∨ v 68 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d17615 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 57 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u12x0 (d16688 v h) b80 (neg2 b6) b76 b25 (neg2 b57) b18 b17 (neg2 b79) b71 (neg2 b3) b33
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b35 : ¬ v 35 := u17x0 (d17610 v h) (neg2 b21) (neg2 b75) b71 (neg2 b57) b153 (neg2 b116) (neg2 b27) b76 b33 (neg2 b6) b189 b70 (neg2 b79) b73 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b41 : v 41 := u13x0 (d17612 v h) b4 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b12 : ¬ v 12 := u8x0 (d17613 v h) b43 (neg2 b41) b59 (neg2 b57) b76 b73 (neg2 b3)
  have b8 : ¬ v 8 := u14x0 (d17614 v h) (neg2 b41) (neg2 b5) (neg2 b20) (neg2 b21) (neg2 b57) b80 b68 b153 (neg2 b27) (neg2 b6) b189 (neg2 b79) (neg2 b3)
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d17616 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 11 ∨ ¬ v 9 ∨ v 37 ∨ v 10 ∨ v 192 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 116 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 73 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x0 (d16686 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b61 : ¬ v 61 := u4x2 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  exact u5x5 h.g40.c5235 b10 b37 b158 b194 b61

theorem d17617 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b67 : v 67 := u8x5 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b66 (neg2 b27)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b75 : v 75 := u15x0 (d17616 v h) (neg2 b11) (neg2 b9) b37 b10 b192 b156 (neg2 b57) (neg2 b116) b76 (neg2 b6) (neg2 b101) b73 (neg2 b3) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b23 : ¬ v 23 := u4x1 h.g5.c413 (neg2 b20) (neg2 b36) (neg2 b39)
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b49 : ¬ v 49 := u15x0 (d17609 v h) b22 (neg2 b12) b160 b8 b132 b127 b161 (neg2 b57) (neg2 b116) (neg2 b27) b76 (neg2 b6) b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b46 : v 46 := u5x2 h.g42.c5659 b22 b38 b199 b62
  have b163 : v 163 := u5x2 h.g42.c5587 b22 b127 b199 b62
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b41 : ¬ v 41 := u4x2 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b46)
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b240 : ¬ v 240 := u5x0 (d17008 v h) b7 (neg2 b67) b330 b331
  exact u4x4 (d8044 v h) b240 b25 b49 b41

theorem d17618 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 71 ∨ ¬ v 57 ∨ ¬ v 116 ∨ v 25 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x0 (d16686 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b8 : v 8 := u5x0 h.g11.c1240 (neg2 b69) b12 (neg2 b71) b80
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b176 : ¬ v 176 := u5x2 (d17195 v h) b12 (neg2 b69) b175 b174
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b20 : v 20 := u6x1 (d16974 v h) (neg2 b240) b310 (neg2 b74) b311 b309
  have b19 : v 19 := u6x0 (d16975 v h) (neg2 b235) b310 (neg2 b74) b311 b309
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d17619 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b71 : v 71 := u11x0 (d17615 v h) (neg2 b57) (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u11x0 (d17617 v h) (neg2 b57) (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u11x0 (d17618 v h) (neg2 b71) (neg2 b57) (neg2 b116) b25 b76 (neg2 b6) (neg2 b74) (neg2 b69) b17 (neg2 b3)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b41 : v 41 := u13x0 (d17612 v h) b4 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b8 : ¬ v 8 := u14x0 (d17614 v h) (neg2 b41) (neg2 b5) (neg2 b20) (neg2 b21) (neg2 b57) b80 b68 b153 (neg2 b27) (neg2 b6) b189 (neg2 b79) (neg2 b3)
  have b12 : ¬ v 12 := u8x0 (d17613 v h) b43 (neg2 b41) b59 (neg2 b57) b76 b73 (neg2 b3)
  exact u5x5 h.g11.c1213 b8 b77 b12 (neg2 b71) b80

theorem d17620 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 235 ∨ v 230 ∨ ¬ v 11 ∨ v 127 ∨ ¬ v 9 ∨ v 37 ∨ v 10 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b194 : v 194 := u5x3 h.g40.c5251 b10 b37 b45 b230
  exact u5x5 h.g35.c4468 b18 b127 b42 (neg2 b194) b235

theorem d17621 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 75 ∨ v 234 ∨ v 229 ∨ v 93 ∨ v 80 ∨ v 68 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b67 : v 67 := u8x5 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b66 (neg2 b27)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b46 : ¬ v 46 := u10x0 (d17620 v h) b235 b230 (neg2 b11) b127 (neg2 b9) b37 b10 (neg2 b2) b18
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u5x5 h.g17.c2165 b41 b45 b46 b47 b68

theorem d17622 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 71 ∨ v 12 ∨ ¬ v 41 ∨ ¬ v 5 ∨ v 57 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b49 : ¬ v 49 := u7x1 (d16793 v h) (neg2 b41) (neg2 b14) (neg2 b6) b76 b73 (neg2 b3)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  exact u14x14 (d16676 v h) (neg2 b29) (neg2 b21) b194 b230 b158 (neg2 b27) b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6) b77

theorem d17623 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 8 ∨ v 71 ∨ v 178 ∨ v 142 ∨ ¬ v 5 ∨ v 96 ∨ v 57 ∨ v 80 ∨ v 68 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 106 ∨ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b78 : v 78 := u7x4 (d17467 v h) (neg2 b8) b80 (neg2 b5) (neg2 b59) b77 (neg2 b6)
  have b63 : v 63 := u13x1 (d16768 v h) (neg2 b8) (neg2 b59) b96 b68 (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c605 (neg2 b27) (neg2 b59) (neg2 b63)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b72 : v 72 := u5x4 h.g20.c2872 b58 b61 b70 b71
  exact u7x7 (d16840 v h) (neg2 b72) (neg2 b69) b250 b142 b14 b178 b214

theorem d17624 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 41 ∨ v 142 ∨ ¬ v 38 ∨ ¬ v 5 ∨ v 75 ∨ v 57 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b8 : v 8 := u16x0 (d17622 v h) b71 b12 (neg2 b41) (neg2 b5) b57 b153 (neg2 b27) b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b59 : ¬ v 59 := u16x0 (d17623 v h) (neg2 b8) b71 b178 b142 (neg2 b5) b96 b57 b80 b68 b25 (neg2 b27) (neg2 b6) (neg2 b106) b70 (neg2 b79)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b60 : ¬ v 60 := u4x2 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b62)
  have b78 : v 78 := u5x2 h.g21.c2983 b60 b77 (neg2 b95) b80
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  exact u4x4 h.g8.c695 (neg2 b37) (neg2 b38) (neg2 b61) (neg2 b62)

theorem d17625 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 8 ∨ v 178 ∨ ¬ v 46 ∨ v 142 ∨ ¬ v 38 ∨ ¬ v 5 ∨ v 96 ∨ v 57 ∨ v 80 ∨ v 68 ∨ v 153 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : v 78 := u7x4 (d17467 v h) (neg2 b8) b80 (neg2 b5) (neg2 b59) b77 (neg2 b6)
  have b63 : v 63 := u13x1 (d16768 v h) (neg2 b8) (neg2 b59) b96 b68 (neg2 b106) (neg2 b27) b25 b77 b80 (neg2 b6) b57 (neg2 b79)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c605 (neg2 b27) (neg2 b59) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b11 : v 11 := u4x3 (d7922 v h) b80 b13 b7
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b72 : ¬ v 72 := u7x0 (d16840 v h) (neg2 b69) b250 b142 b14 b178 b214
  have b47 : ¬ v 47 := u4x3 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  exact u5x5 h.g17.c2228 b42 b45 b70 b47 b72

theorem d17626 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 146 ∨ v 142 ∨ ¬ v 38 ∨ ¬ v 5 ∨ v 75 ∨ v 57 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ v 81 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inl z))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b71 : v 71 := u17x0 (d17624 v h) (neg2 b41) b142 (neg2 b38) (neg2 b5) b75 b57 b153 (neg2 b27) b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b8 : v 8 := u5x0 h.g11.c1240 (neg2 b69) b12 (neg2 b71) b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b16 : ¬ v 16 := u8x0 (d13048 v h) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b59 : ¬ v 59 := u19x0 (d17625 v h) (neg2 b8) b178 (neg2 b46) b142 (neg2 b38) (neg2 b5) b96 b57 b80 b68 b153 b25 (neg2 b27) (neg2 b6) b189 (neg2 b106) b70 (neg2 b79)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b60 : ¬ v 60 := u4x2 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b62)
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b218 : v 218 := u8x4 (d17392 v h) (neg2 b69) b148 b256 b182 b219 b183 b16
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b52 : v 52 := u3x2 h.g22.c3174 (neg2 b110) (neg2 b90)
  have b51 : v 51 := u5x0 h.g19.c2583 b73 (neg2 b90) b75 b76
  exact u4x4 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d17627 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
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
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b57 : ¬ v 57 := u10x0 (d17619 v h) (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : ¬ v 35 := u19x0 (d17621 v h) b75 b234 b229 b93 b80 b68 b153 (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b106) (neg2 b2) (neg2 b79) b73 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b41 : ¬ v 41 := u17x0 (d17626 v h) b146 b142 (neg2 b38) (neg2 b5) b75 b57 b153 (neg2 b27) b76 b81 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b12 : ¬ v 12 := u4x1 h.g3.c313 (neg2 b3) (neg2 b49) (neg2 b54)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : v 311 := u5x3 (d16971 v h) b248 b310 (neg2 b74) b309
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  have b19 : v 19 := u3x2 h.g49.c6846 (neg2 b311) (neg2 b199)
  have b20 : v 20 := u3x2 h.g49.c6847 (neg2 b311) (neg2 b204)
  have b21 : ¬ v 21 := u15x4 (d16675 v h) b9 (neg2 b5) b77 (neg2 b37) b194 b230 b158 b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b71 : v 71 := u5x3 h.g12.c1418 b18 b21 (neg2 b74) b72
  exact u5x5 h.g11.c1213 b8 b77 b12 (neg2 b71) b80

theorem d17628 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 230 ∨ ¬ v 21 ∨ ¬ v 75 ∨ v 234 ∨ v 93 ∨ v 80 ∨ v 68 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b67 : v 67 := u8x5 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b66 (neg2 b27)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b46 : ¬ v 46 := u10x0 (d17620 v h) b235 b230 (neg2 b11) b127 (neg2 b9) b37 b10 (neg2 b2) b18
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b54)
  have b158 : v 158 := u5x2 h.g40.c5239 b10 b37 b53 b230
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d17629 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 71 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 57 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u16x2 (d17622 v h) b8 b71 (neg2 b41) (neg2 b5) b57 b153 (neg2 b27) b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b29 : v 29 := u5x1 h.g14.c1593 b25 b30 (neg2 b79) b68
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d17630 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 142 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 57 ∨ v 153 ∨ ¬ v 27 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b8 : v 8 := u17x0 (d17629 v h) b71 (neg2 b41) (neg2 b5) (neg2 b20) (neg2 b21) b57 b153 (neg2 b27) b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b59 : ¬ v 59 := u16x0 (d17623 v h) (neg2 b8) b71 b178 b142 (neg2 b5) b96 b57 b80 b68 b25 (neg2 b27) (neg2 b6) (neg2 b106) b70 (neg2 b79)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x1 h.g8.c692 (neg2 b36) (neg2 b60) (neg2 b62)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17631 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 71 ∨ v 165 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 57 ∨ v 80 ∨ v 68 ∨ ¬ v 84 ∨ v 153 ∨ v 25 ∨ ¬ v 27 ∨ v 189 ∨ ¬ v 69 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b166 : ¬ v 166 := u3x0 h.g26.c3542 (neg2 b71) b8
  have b78 : v 78 := u5x2 h.g11.c1195 b8 b77 (neg2 b71) b80
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d17632 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b57 : ¬ v 57 := u10x0 (d17619 v h) (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b75 : v 75 := u10x0 (d17627 v h) (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b35 : ¬ v 35 := u18x0 (d17628 v h) b230 (neg2 b21) (neg2 b75) b234 b93 b80 b68 b153 (neg2 b27) b76 (neg2 b6) b189 (neg2 b106) (neg2 b2) (neg2 b79) (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u13x0 (d17612 v h) b4 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b71 : v 71 := u17x0 (d17630 v h) b142 (neg2 b41) (neg2 b5) (neg2 b20) (neg2 b21) b57 b153 (neg2 b27) b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b8 : v 8 := u16x0 (d17631 v h) (neg2 b71) b165 (neg2 b5) (neg2 b20) (neg2 b21) b57 b80 b68 (neg2 b84) b153 b25 (neg2 b27) b189 (neg2 b69) (neg2 b79)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b16 : ¬ v 16 := u8x0 (d13048 v h) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b32 : v 32 := u5x4 h.g14.c1658 b26 b29 b70 (neg2 b79)
  have b15 : v 15 := u5x1 (d16815 v h) b219 (neg2 b66) b183 b255
  exact u4x4 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27) (neg2 b32)

theorem d17633 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 57 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b153 : ¬ v 153 := u8x4 (d17575 v h) b76 (neg2 b25) b33 (neg2 b6) (neg2 b79) b17 (neg2 b3)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b26 : ¬ v 26 := u11x0 (d16657 v h) (neg2 b6) b80 b78 (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b3) b33
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b261 : ¬ v 261 := u14x0 (d16660 v h) b10 b60 b28 b14 b12 b26 b27 (neg2 b6) (neg2 b57) b18 b17 (neg2 b79) (neg2 b3)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  exact u6x6 (d17022 v h) (neg2 b248) b22 b337 b338 b339 (neg2 b75)

theorem d17634 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 35 ∨ ¬ v 80 ∨ v 68 ∨ ¬ v 21 ∨ v 153 ∨ ¬ v 30 ∨ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b19 : v 19 := u7x5 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b5
  have b67 : v 67 := u7x3 (d13130 v h) (neg2 b19) b68 (neg2 b21) (neg2 b6) b5 b66
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b29 : ¬ v 29 := u4x2 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b30)
  exact u5x5 h.g14.c1657 b26 b29 b70 (neg2 b79) (neg2 b80)

theorem d17635 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 215 ∨ v 251 ∨ v 179 ∨ ¬ v 80 ∨ v 68 ∨ ¬ v 84 ∨ v 14 ∨ ¬ v 21 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 94 ∨ v 153 ∨ ¬ v 30 ∨ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 189 ∨ v 154 ∨ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inl z))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u14x0 (d17634 v h) (neg2 b35) (neg2 b80) b68 (neg2 b21) b153 (neg2 b30) b27 b76 (neg2 b6) b189 (neg2 b106) b70 (neg2 b79)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b23 : v 23 := u6x5 (d11585 v h) (neg2 b74) b13 b215 b179 b251
  have b37 : ¬ v 37 := u4x2 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b39)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d17636 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 30 ∨ v 76 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d17637 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u8x4 (d17575 v h) b76 (neg2 b25) b33 (neg2 b6) (neg2 b79) b17 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : v 80 := u11x0 (d17633 v h) (neg2 b57) (neg2 b25) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b35 : ¬ v 35 := u23x0 (d17635 v h) b215 b251 b179 (neg2 b80) b68 (neg2 b84) b14 (neg2 b21) b156 b228 b192 b94 b153 (neg2 b30) b27 b76 (neg2 b6) b189 b154 b70 (neg2 b79) b18
  have b41 : ¬ v 41 := u8x0 (d17636 v h) (neg2 b57) (neg2 b25) (neg2 b30) b76 (neg2 b6) b73 (neg2 b3)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b26 : v 26 := u3x2 h.g23.c3254 (neg2 b121) (neg2 b80)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b199 : ¬ v 199 := u5x3 h.g38.c4840 b27 b35 (neg2 b163) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  exact u4x4 (d17273 v h) b93 (neg2 b235) b233 b234

theorem d17638 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 41 ∨ v 66 ∨ v 5 ∨ v 235 ∨ v 68 ∨ ¬ v 21 ∨ v 153 ∨ ¬ v 25 ∨ ¬ v 30 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b22 : v 22 := u8x2 (d16066 v h) (neg2 b41) b127 (neg2 b30) b235 b18 (neg2 b26) (neg2 b25)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b37 : ¬ v 37 := u4x2 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b38)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d17639 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 36 ∨ v 80 ∨ v 235 ∨ v 247 ∨ v 68 ∨ ¬ v 21 ∨ v 14 ∨ ¬ v 75 ∨ v 93 ∨ v 153 ∨ ¬ v 25 ∨ ¬ v 30 ∨ v 78 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ v 70 ∨ ¬ v 79 ∨ v 309 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b26 : ¬ v 26 := u15x0 (d17638 v h) (neg2 b41) b66 b5 b235 b68 (neg2 b21) b153 (neg2 b25) (neg2 b30) b76 b33 b189 (neg2 b2) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b72 : ¬ v 72 := u7x0 (d16840 v h) (neg2 b69) b250 b142 b14 b178 b214
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b199 : v 199 := u5x3 h.g42.c5657 b22 b38 b46 b235
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u5x5 (d16971 v h) b248 b310 (neg2 b74) b311 b309

theorem d17640 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 80 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b57 : ¬ v 57 := u10x0 (d17637 v h) (neg2 b25) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b153 : ¬ v 153 := u8x4 (d17575 v h) b76 (neg2 b25) b33 (neg2 b6) (neg2 b79) b17 (neg2 b3)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b41 : ¬ v 41 := u23x0 (d17639 v h) b36 b80 b235 b247 b68 (neg2 b21) b14 (neg2 b75) b93 b153 (neg2 b25) (neg2 b30) b78 b76 b33 (neg2 b6) b189 b70 (neg2 b79) b309 (neg2 b3) b18
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u5x1 h.g41.c5510 b12 b158 b54 b230
  have b198 : v 198 := u5x3 (d17224 v h) b5 b196 (neg2 b199) b197
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  exact u5x5 (d17383 v h) b26 (neg2 b122) b271 b272 b270

theorem d17641 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u10x0 (d17637 v h) (neg2 b25) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b153 : ¬ v 153 := u8x4 (d17575 v h) b76 (neg2 b25) b33 (neg2 b6) (neg2 b79) b17 (neg2 b3)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b36 : v 36 := u11x0 (d17640 v h) b80 (neg2 b25) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b38 : v 38 := u5x2 h.g15.c1834 b33 b37 b67 b68
  have b237 : ¬ v 237 := u3x0 h.g31.c3997 (neg2 b66) b7
  have b22 : ¬ v 22 := u4x1 h.g5.c412 (neg2 b20) (neg2 b36) (neg2 b38)
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b303 : v 303 := u4x3 (d16957 v h) b248 (neg2 b66) b302
  have b212 : v 212 := u2x1 h.g48.c6777 (neg2 b303)
  have b204 : ¬ v 204 := u3x1 h.g48.c6781 (neg2 b303) b7
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b163 : ¬ v 163 := u5x2 h.g37.c4781 b27 b132 b204 b240
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d17642 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 80 ∨ v 230 ∨ v 251 ∨ v 68 ∨ ¬ v 84 ∨ ¬ v 21 ∨ v 156 ∨ v 192 ∨ v 14 ∨ v 12 ∨ v 153 ∨ ¬ v 30 ∨ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 189 ∨ v 154 ∨ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u14x0 (d17634 v h) (neg2 b35) (neg2 b80) b68 (neg2 b21) b153 (neg2 b30) b27 b76 (neg2 b6) b189 (neg2 b106) b70 (neg2 b79)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c530 (neg2 b30) (neg2 b38) (neg2 b39)
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b23 : v 23 := u6x5 (d11585 v h) (neg2 b74) b13 b215 b179 b251
  have b37 : ¬ v 37 := u4x2 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b39)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d17643 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 14 ∨ ¬ v 75 ∨ v 153 ∨ v 78 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 74 ∨ v 112 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b16 : v 16 := u5x4 h.g11.c1227 b8 (neg2 b69) b78 b14
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  have b36 : ¬ v 36 := u4x2 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b40)
  have b37 : ¬ v 37 := u4x2 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b40)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d17645 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b153 : ¬ v 153 := u8x4 (d17575 v h) b76 (neg2 b25) b33 (neg2 b6) (neg2 b79) b17 (neg2 b3)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u10x0 (d17637 v h) (neg2 b25) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b75 : v 75 := u8x0 (d16757 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b14 : ¬ v 14 := u8x0 (d16759 v h) (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b80 : v 80 := u10x0 (d17641 v h) (neg2 b25) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u21x0 (d17642 v h) (neg2 b80) b230 b251 b68 (neg2 b84) (neg2 b21) b156 b192 b14 b12 b153 (neg2 b30) b27 b76 (neg2 b6) b189 b154 b70 (neg2 b79) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b8 : v 8 := u12x0 (d17643 v h) (neg2 b5) (neg2 b21) b14 (neg2 b75) b153 b78 (neg2 b6) b189 (neg2 b74) b112 (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b201 : ¬ v 201 := u3x0 h.g29.c3765 (neg2 b66) b7
  have b237 : ¬ v 237 := u3x0 h.g31.c3997 (neg2 b66) b7
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3533 (neg2 b66) b7
  have b168 : v 168 := u5x2 h.g38.c4826 b27 b35 b204 b240
  exact u5x5 (d17177 v h) b7 (neg2 b168) b167 b165 b166

theorem d17646 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 57 ∨ v 25 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b71 : v 71 := u12x9 (d16688 v h) b75 b80 (neg2 b6) b76 b25 (neg2 b57) b18 b17 (neg2 b79) (neg2 b3) b33
  exact u11x11 (d17618 v h) b75 (neg2 b71) (neg2 b57) (neg2 b116) b25 b76 (neg2 b6) (neg2 b74) (neg2 b69) b17 (neg2 b3)

theorem d17647 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 57 ∨ v 80 ∨ v 77 ∨ v 78 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d17648 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 80 ∨ v 77 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : ¬ v 8 := u7x0 (d17647 v h) (neg2 b41) (neg2 b57) b80 b77 b78 (neg2 b3)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b44 : v 44 := u7x1 (d15077 v h) b78 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d17649 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 204 ∨ ¬ v 163 ∨ v 162 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 80 ∨ v 68 ∨ ¬ v 84 ∨ v 25 ∨ v 78 ∨ v 161 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b5 : ¬ v 5 := u6x2 (d12346 v h) b80 b77 (neg2 b6) (neg2 b35) b78
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b160 : v 160 := u5x4 (d17168 v h) b5 (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b201 : v 201 := u6x3 (d17237 v h) b8 (neg2 b69) b203 (neg2 b204) b202
  exact u3x3 h.g29.c3770 (neg2 b201) (neg2 b86) b44

theorem d17650 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u9x0 (d17645 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b75 : v 75 := u10x0 (d17646 v h) (neg2 b57) b25 b76 b33 (neg2 b6) (neg2 b79) b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b41 : ¬ v 41 := u6x0 (d17648 v h) (neg2 b57) (neg2 b3) b80 b77 b78
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b35 : ¬ v 35 := u16x0 (d17649 v h) (neg2 b204) (neg2 b163) b162 (neg2 b20) (neg2 b21) b80 b68 (neg2 b84) b25 b78 b161 (neg2 b6) (neg2 b106) (neg2 b69) (neg2 b79)
  have b51 : v 51 := u5x3 h.g38.c4843 b27 b35 (neg2 b163) b59
  have b160 : v 160 := u5x4 (d17169 v h) b85 (neg2 b163) b161 b162
  have b5 : v 5 := u5x3 (d10513 v h) b35 b33 (neg2 b163) (neg2 b235)
  have b14 : ¬ v 14 := u7x2 (d12263 v h) (neg2 b51) (neg2 b5) b77 b80 b78 (neg2 b6)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b8 : v 8 := u12x0 (d17643 v h) (neg2 b5) (neg2 b21) b14 (neg2 b75) b153 b78 (neg2 b6) b189 (neg2 b74) b112 (neg2 b69)
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d17651 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 38 ∨ v 10 ∨ v 230 ∨ v 120 ∨ v 156 ∨ ¬ v 11 ∨ v 127 ∨ ¬ v 29 ∨ v 75 ∨ v 235 ∨ ¬ v 30 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 73 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b46)
  have b194 : ¬ v 194 := u5x3 h.g35.c4468 b18 b127 b42 b235
  have b122 : v 122 := u5x1 h.g40.c5197 b10 b45 b194 b230
  have b158 : v 158 := u5x2 h.g41.c5558 b12 b38 b194 b230
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d17652 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 75 ∨ v 235 ∨ v 57 ∨ v 153 ∨ v 25 ∨ ¬ v 30 ∨ v 78 ∨ v 197 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b5 : ¬ v 5 := u6x2 (d12346 v h) b80 b77 (neg2 b6) (neg2 b35) b78
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b9 : ¬ v 9 := u4x0 h.g0.c79 (neg2 b11) (neg2 b29) (neg2 b30)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b41 : ¬ v 41 := u19x0 (d17651 v h) b38 b10 b230 b120 b156 (neg2 b11) b127 (neg2 b29) b75 b235 (neg2 b30) b76 b118 (neg2 b6) (neg2 b101) b73 (neg2 b3) b18
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b53 : ¬ v 53 := u4x2 h.g7.c583 (neg2 b29) (neg2 b30) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b54)
  have b198 : v 198 := u5x3 (d17224 v h) b5 b196 (neg2 b199) b197
  have b122 : v 122 := u5x1 h.g40.c5185 b10 b158 b53 b230
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  exact u3x3 h.g23.c3256 (neg2 b121) (neg2 b92) b50

theorem d17653 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 165 ∨ ¬ v 46 ∨ ¬ v 41 ∨ ¬ v 38 ∨ v 57 ∨ v 80 ∨ ¬ v 84 ∨ v 25 ∨ ¬ v 30 ∨ v 78 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b44 : v 44 := u7x1 (d15077 v h) b78 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b49 : ¬ v 49 := u7x1 (d16793 v h) (neg2 b41) (neg2 b14) (neg2 b6) b76 b73 (neg2 b3)
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b28 : ¬ v 28 := u4x0 h.g6.c552 (neg2 b30) (neg2 b44) (neg2 b46)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  exact u6x6 (d17181 v h) b8 (neg2 b69) (neg2 b168) b167 b165 b166

theorem d17654 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 5 ∨ v 35 ∨ v 75 ∨ v 57 ∨ v 80 ∨ ¬ v 84 ∨ v 25 ∨ v 27 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b8 : v 8 := u17x0 (d17653 v h) b165 (neg2 b46) (neg2 b41) (neg2 b38) b57 b80 (neg2 b84) b25 (neg2 b30) b78 b76 (neg2 b6) (neg2 b69) (neg2 b79) b73 (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b59 : ¬ v 59 := u7x3 (d17467 v h) (neg2 b8) b80 (neg2 b5) b78 b77 (neg2 b6)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  exact u8x8 (d12459 v h) (neg2 b51) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77

theorem d17655 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 57 ∨ v 153 ∨ v 25 ∨ v 27 ∨ v 76 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b35 : ¬ v 35 := u17x0 (d17652 v h) b75 b235 b57 b153 b25 (neg2 b30) b78 b197 b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b41 : ¬ v 41 := u16x0 (d17654 v h) (neg2 b5) b35 b75 b57 b80 (neg2 b84) b25 b27 b76 (neg2 b6) (neg2 b106) (neg2 b69) (neg2 b79) b73 (neg2 b3)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b50 : v 50 := u3x2 h.g22.c3100 (neg2 b101) (neg2 b89)
  have b26 : ¬ v 26 := u4x0 h.g6.c571 (neg2 b30) (neg2 b50) (neg2 b54)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b270 : v 270 := u5x4 (d17383 v h) b26 (neg2 b122) b271 b272
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u3x3 h.g45.c6507 (neg2 b270) (neg2 b163) b27

theorem d17656 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 66 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 84 ∨ v 77 ∨ v 78 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u5x0 h.g16.c2012 b77 b78 b39 (neg2 b84)
  have b37 : v 37 := u5x1 h.g15.c1823 b33 b66 b39 (neg2 b84)
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d17657 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 75 ∨ v 247 ∨ v 93 ∨ v 80 ∨ v 68 ∨ ¬ v 84 ∨ v 153 ∨ v 25 ∨ ¬ v 30 ∨ v 78 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 309 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b5 : ¬ v 5 := u6x2 (d12346 v h) b80 b77 (neg2 b6) (neg2 b35) b78
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b39 : v 39 := u8x0 (d17656 v h) b66 (neg2 b20) (neg2 b21) (neg2 b84) b77 b78 b33
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  exact u5x5 (d16971 v h) b248 b310 (neg2 b74) b311 b309

theorem d17658 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 165 ∨ ¬ v 41 ∨ ¬ v 5 ∨ v 57 ∨ v 80 ∨ ¬ v 84 ∨ v 153 ∨ v 25 ∨ ¬ v 30 ∨ v 78 ∨ v 76 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b44 : v 44 := u7x1 (d15077 v h) b78 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b38 : ¬ v 38 := u17x4 (d17653 v h) b8 b165 (neg2 b46) (neg2 b41) b57 b80 (neg2 b84) b25 (neg2 b30) b78 b76 (neg2 b6) (neg2 b69) (neg2 b79) b73 (neg2 b3)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17659 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 35 ∨ v 57 ∨ v 80 ∨ ¬ v 84 ∨ v 153 ∨ v 25 ∨ v 27 ∨ v 76 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b8 : v 8 := u18x0 (d17658 v h) b165 (neg2 b41) (neg2 b5) b57 b80 (neg2 b84) b153 b25 (neg2 b30) b78 b76 (neg2 b6) b189 (neg2 b69) (neg2 b79) b73 (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b59 : ¬ v 59 := u7x3 (d17467 v h) (neg2 b8) b80 (neg2 b5) b78 b77 (neg2 b6)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  exact u8x8 (d12459 v h) (neg2 b51) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77

theorem d17660 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17632 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u9x0 (d17645 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b57 : ¬ v 57 := u9x0 (d17650 v h) b76 b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b75 : v 75 := u13x0 (d17655 v h) b57 b153 b25 b27 b76 b118 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b35 : ¬ v 35 := u21x0 (d17657 v h) (neg2 b20) (neg2 b21) (neg2 b75) b247 b93 b80 b68 (neg2 b84) b153 b25 (neg2 b30) b78 b33 (neg2 b6) b189 (neg2 b106) (neg2 b69) (neg2 b79) b309 b18
  have b41 : ¬ v 41 := u16x0 (d17659 v h) b35 b57 b80 (neg2 b84) b153 b25 b27 b76 (neg2 b6) b189 (neg2 b106) (neg2 b69) (neg2 b79) b73 (neg2 b3)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u3x3 h.g45.c6507 (neg2 b270) (neg2 b163) b27

theorem d17661 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 157 ∨ v 121 ∨ v 118 ∨ ¬ v 74 ∨ v 154 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d17662 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 57 ∨ v 27 ∨ ¬ v 76 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b59 : ¬ v 59 := u13x1 (d17455 v h) b5 b27 (neg2 b6) b67 (neg2 b21) b57 b33 (neg2 b76) b153 b189 (neg2 b79) b17
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  exact u15x15 (d17458 v h) b5 (neg2 b62) b198 (neg2 b96) b27 (neg2 b6) b67 b75 (neg2 b21) b57 (neg2 b76) b153 b189 (neg2 b79) b17

theorem d17663 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 230 ∨ v 95 ∨ v 57 ∨ v 80 ∨ v 4 ∨ v 161 ∨ v 153 ∨ v 27 ∨ ¬ v 83 ∨ v 193 ∨ v 157 ∨ v 121 ∨ v 118 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 101 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b59 : v 59 := u16x2 (d17459 v h) (neg2 b35) (neg2 b5) b80 b161 b27 b78 (neg2 b6) b95 (neg2 b83) (neg2 b74) b57 b157 b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b38 : ¬ v 38 := u9x3 (d17462 v h) (neg2 b35) b194 b158 b58 (neg2 b59) b230 (neg2 b6) b71
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b12 : v 12 := u5x0 h.g41.c5558 b38 b158 b194 b230
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d17664 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 5 ∨ v 80 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 83 ∨ v 75 ∨ v 157 ∨ v 121 ∨ v 118 ∨ ¬ v 6 ∨ v 70 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b71 : ¬ v 71 := u5x4 (d12033 v h) b8 (neg2 b69) b112 b110
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b46 : v 46 := u5x2 h.g18.c2268 b43 b73 b75 (neg2 b88)
  have b30 : ¬ v 30 := u8x3 (d16753 v h) (neg2 b41) (neg2 b88) b75 (neg2 b25) (neg2 b6) b73 (neg2 b3)
  have b45 : v 45 := u5x1 h.g17.c2223 b42 b70 b71 (neg2 b88)
  have b22 : v 22 := u5x2 (d14985 v h) b30 (neg2 b79) (neg2 b77) b27
  exact u4x4 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b45) (neg2 b46)

theorem d17665 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 41 ∨ v 35 ∨ ¬ v 5 ∨ v 57 ∨ v 80 ∨ ¬ v 76 ∨ v 81 ∨ ¬ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b8 : v 8 := u18x0 (d17664 v h) (neg2 b77) (neg2 b41) (neg2 b5) b80 (neg2 b21) (neg2 b25) (neg2 b83) b75 b157 b121 b118 (neg2 b6) b70 (neg2 b79) b73 (neg2 b3) b18
  have b59 : ¬ v 59 := u16x3 (d17456 v h) (neg2 b8) b124 (neg2 b5) b80 b125 b161 b197 b27 b78 (neg2 b6) (neg2 b21) (neg2 b74) b81 (neg2 b76) b18
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  exact u6x6 (d17172 v h) (neg2 b77) b27 (neg2 b163) b161 b162 b160

theorem d17666 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 77 ∨ v 43 ∨ v 35 ∨ ¬ v 5 ∨ v 80 ∨ v 78 ∨ v 27 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b59 : v 59 := u5x4 h.g38.c4852 b27 b35 b43 b51
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d17667 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 35 ∨ ¬ v 5 ∨ v 57 ∨ v 80 ∨ ¬ v 76 ∨ v 81 ∨ ¬ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b77 : ¬ v 77 := u13x0 (d17665 v h) (neg2 b41) b35 (neg2 b5) b57 b80 (neg2 b76) b81 (neg2 b6) (neg2 b79) b17 (neg2 b3) b18
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b59 : ¬ v 59 := u16x3 (d17456 v h) (neg2 b8) b124 (neg2 b5) b80 b125 b161 b197 b27 b78 (neg2 b6) (neg2 b21) (neg2 b74) b81 (neg2 b76) b18
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u8x8 (d12459 v h) (neg2 b51) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77

theorem d17668 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u8x0 (d17660 v h) b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b57 : ¬ v 57 := u11x5 (d16657 v h) (neg2 b26) (neg2 b6) b80 b78 (neg2 b25) b18 b17 (neg2 b79) (neg2 b3) b33
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b5 : v 5 := u10x0 (d17662 v h) b57 b27 (neg2 b76) b33 (neg2 b6) b189 (neg2 b106) (neg2 b79) b17
  have b35 : ¬ v 35 := u21x0 (d17663 v h) (neg2 b5) b230 b95 b57 b80 b4 b161 b153 b27 (neg2 b83) b193 b157 b121 b118 (neg2 b6) b189 (neg2 b101) b17 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b41 : ¬ v 41 := u12x0 (d17667 v h) b35 (neg2 b5) b57 b80 (neg2 b76) b81 (neg2 b6) (neg2 b79) b17 (neg2 b3) b18
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : v 198 := u5x3 (d17225 v h) b89 b196 (neg2 b199) b197
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b162 : ¬ v 162 := u3x0 h.g26.c3521 (neg2 b92) b51
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b59 : v 59 := u14x3 (d17460 v h) (neg2 b261) b35 b162 (neg2 b6) (neg2 b25) (neg2 b74) b118 b57 b121 (neg2 b79) b17 (neg2 b3) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b8 : ¬ v 8 := u16x0 (d17456 v h) b124 (neg2 b5) (neg2 b59) b80 b125 b161 b197 b27 b78 (neg2 b6) (neg2 b21) (neg2 b74) b81 (neg2 b76) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  exact u4x4 (d17377 v h) b132 b271 b272 b270

theorem d17669 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 120 ∨ ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 101 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b95 : ¬ v 95 := u3x1 h.g23.c3249 (neg2 b120) b58
  have b96 : ¬ v 96 := u5x4 h.g21.c2918 b59 b73 b62 b75
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d17670 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 120 ∨ ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 101 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b88 : ¬ v 88 := u8x1 (d16753 v h) (neg2 b41) b75 (neg2 b30) (neg2 b25) (neg2 b6) b73 (neg2 b3)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d17671 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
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
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b76 : v 76 := u8x0 (d17660 v h) b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b80 : v 80 := u8x0 (d17668 v h) b33 (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b34 : ¬ v 34 := u7x2 (d9148 v h) (neg2 b30) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b57 : ¬ v 57 := u11x0 (d17669 v h) (neg2 b120) (neg2 b30) (neg2 b26) (neg2 b25) b75 (neg2 b6) (neg2 b106) (neg2 b101) b73 (neg2 b3)
  have b41 : ¬ v 41 := u11x0 (d17670 v h) (neg2 b120) (neg2 b30) (neg2 b26) (neg2 b25) b75 (neg2 b6) (neg2 b106) (neg2 b101) b73 (neg2 b3)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  exact u5x5 (d17225 v h) b89 b196 (neg2 b199) b198 b197

theorem d17672 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 80 ∨ v 77 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u6x0 (d17403 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b14 : ¬ v 14 := u6x0 (d17404 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17673 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 45 ∨ v 72 ∨ ¬ v 157 ∨ ¬ v 41 ∨ ¬ v 84 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 106 ∨ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b96 : ¬ v 96 := u5x2 (d16635 v h) (neg2 b157) (neg2 b57) (neg2 b84) (neg2 b33)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b95 : ¬ v 95 := u5x3 h.g20.c2875 b58 b61 b70 b72
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d17674 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 153 ∨ v 76 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4685 b35 b43 (neg2 b199) b225
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b57 : ¬ v 57 := u11x0 (d17673 v h) (neg2 b45) b72 (neg2 b157) (neg2 b41) (neg2 b84) (neg2 b33) (neg2 b6) (neg2 b106) b70 (neg2 b3)
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g8.c704 (neg2 b41) (neg2 b45) (neg2 b49)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b55 : v 55 := u5x3 h.g19.c2553 b50 b53 b70 b72
  exact u4x4 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49) (neg2 b55)

theorem d17675 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b33 : v 33 := u7x0 (d17671 v h) (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b153 : v 153 := u7x0 (d17672 v h) b80 b77 (neg2 b33) (neg2 b6) b189 (neg2 b3)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4685 b35 b43 (neg2 b199) b225
  have b27 : ¬ v 27 := u9x0 (d17674 v h) (neg2 b153) b76 (neg2 b33) (neg2 b6) (neg2 b79) b17 (neg2 b3) b18
  have b59 : v 59 := u5x4 h.g38.c4849 b27 b35 b43 (neg2 b199)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b8 : ¬ v 8 := u7x0 (d17467 v h) b80 (neg2 b5) (neg2 b59) b78 b77 (neg2 b6)
  exact u5x5 h.g11.c1225 b8 (neg2 b69) b78 b14 b80

theorem d17676 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u7x0 (d17671 v h) (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b76 : v 76 := u7x0 (d17675 v h) (neg2 b6) b189 (neg2 b79) b17 (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b5 : v 5 := u8x0 (d11698 v h) b197 b161 (neg2 b74) b17 b35 b57 (neg2 b76)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b8 : ¬ v 8 := u6x0 (d17403 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b14 : ¬ v 14 := u6x0 (d17404 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b16 : ¬ v 16 := u6x0 (d17512 v h) (neg2 b6) (neg2 b33) b153 b189 (neg2 b3)
  exact u5x5 h.g11.c1227 b8 (neg2 b69) b78 b14 b16

theorem d17677 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 59 ∨ ¬ v 57 ∨ v 76 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  exact u4x4 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57) (neg2 b62)

theorem d17678 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b12 : ¬ v 12 := u8x0 (d17613 v h) b43 (neg2 b41) b59 (neg2 b57) b76 b73 (neg2 b3)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d17679 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 35 ∨ ¬ v 163 ∨ ¬ v 121 ∨ v 158 ∨ v 162 ∨ ¬ v 84 ∨ ¬ v 21 ∨ v 228 ∨ v 192 ∨ ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 6 ∨ v 70 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b61 : v 61 := u5x1 h.g20.c2875 b58 b70 (neg2 b95) b72
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d17680 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 153 ∨ ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 118 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b75 : v 75 := u7x0 (d17677 v h) b59 (neg2 b57) b76 b6 b73 (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b41 : ¬ v 41 := u8x0 (d17678 v h) (neg2 b57) (neg2 b27) (neg2 b25) b76 b6 b73 (neg2 b3)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u17x0 (d17679 v h) (neg2 b35) (neg2 b163) (neg2 b121) b158 b162 (neg2 b84) (neg2 b21) b228 b192 (neg2 b57) (neg2 b27) (neg2 b25) b6 b70 (neg2 b3) b18
  have b4 : v 4 := u13x1 (d17612 v h) b41 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b34 : ¬ v 34 := u6x5 (d16665 v h) (neg2 b14) (neg2 b2) (neg2 b4) b153 b189
  exact u5x5 h.g16.c1898 b34 b37 b70 b71 (neg2 b84)

theorem d17681 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b75 : v 75 := u7x0 (d17677 v h) b59 (neg2 b57) b76 b6 b73 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : ¬ v 41 := u8x0 (d17678 v h) (neg2 b57) (neg2 b27) (neg2 b25) b76 b6 b73 (neg2 b3)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b35 : ¬ v 35 := u12x0 (d17680 v h) b153 (neg2 b57) (neg2 b27) (neg2 b25) b76 b118 b189 (neg2 b79) b17 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4673 b35 (neg2 b163) b189 b225
  have b194 : v 194 := u5x3 h.g37.c4747 b6 b35 b158 b59
  have b199 : ¬ v 199 := u5x3 h.g37.c4750 b6 b35 b158 b59
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b4 : v 4 := u13x1 (d17612 v h) b41 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b233 : v 233 := u5x3 (d17274 v h) b6 (neg2 b69) (neg2 b235) b234
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  exact u5x5 (d17341 v h) b58 (neg2 b122) (neg2 b95) b356 b355

theorem d17682 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 6 ∨ ¬ v 69 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u7x7 (d16839 v h) b43 b75 b6 b76 (neg2 b69) (neg2 b41) b73

theorem d17683 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 6 ∨ ¬ v 69 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d17684 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 35 ∨ ¬ v 41 ∨ v 230 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 118 ∨ v 6 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u5x1 h.g36.c4709 b6 b43 b194 b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  exact u7x7 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b72 b70

theorem d17685 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 59 ∨ ¬ v 163 ∨ ¬ v 121 ∨ v 26 ∨ v 66 ∨ ¬ v 35 ∨ v 160 ∨ v 43 ∨ v 68 ∨ v 153 ∨ v 57 ∨ ¬ v 27 ∨ v 76 ∨ v 6 ∨ v 189 ∨ v 70 ∨ ¬ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u6x4 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b160
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  exact u4x4 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59) (neg2 b63)

theorem d17686 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ ¬ v 59 ∨ v 26 ∨ ¬ v 35 ∨ ¬ v 27 ∨ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b34 : v 34 := u8x3 (d16575 v h) b72 (neg2 b79) b70 (neg2 b27) (neg2 b35) b26 b71
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  exact u5x5 h.g20.c2872 b58 b61 b70 b71 b72

theorem d17687 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 163 ∨ ¬ v 261 ∨ ¬ v 121 ∨ v 26 ∨ v 66 ∨ ¬ v 35 ∨ v 160 ∨ ¬ v 41 ∨ v 247 ∨ v 68 ∨ v 153 ∨ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 6 ∨ v 189 ∨ v 70 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b46 : v 46 := u19x0 (d17685 v h) (neg2 b59) (neg2 b163) (neg2 b121) b26 b66 (neg2 b35) b160 b43 b68 b153 b57 (neg2 b27) b76 b6 b189 b70 (neg2 b79) b73
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b72 : v 72 := u8x0 (d17686 v h) b71 (neg2 b59) b26 (neg2 b35) (neg2 b27) b70 (neg2 b79)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b176 : ¬ v 176 := u5x2 (d17195 v h) b12 (neg2 b69) b175 b174
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d17688 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 5 ∨ ¬ v 41 ∨ v 153 ∨ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 118 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u9x0 (d17683 v h) b57 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b17 (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b26 : ¬ v 26 := u13x0 (d17684 v h) (neg2 b35) (neg2 b41) b230 (neg2 b75) (neg2 b27) (neg2 b25) b118 b6 b70 b17 (neg2 b3) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b59 : ¬ v 59 := u22x0 (d17687 v h) (neg2 b163) (neg2 b261) (neg2 b121) b26 b66 (neg2 b35) b160 (neg2 b41) b247 b68 b153 b57 (neg2 b27) (neg2 b25) b76 b6 b189 b70 (neg2 b79) b73 (neg2 b3)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  have b162 : v 162 := u6x4 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b160
  have b22 : ¬ v 22 := u4x1 h.g6.c499 (neg2 b21) (neg2 b61) (neg2 b62)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b311 : v 311 := u5x3 (d16971 v h) b248 b310 (neg2 b74) b309
  have b194 : v 194 := u5x3 h.g40.c5233 b10 b37 b158 b230
  exact u3x3 h.g49.c6845 (neg2 b311) (neg2 b194) b18

theorem d17689 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 43 ∨ v 230 ∨ v 57 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 6 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b51 : v 51 := u5x3 h.g37.c4715 b6 b122 b43 b230
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  exact u4x4 (d8001 v h) b49 b57 b163 b17

theorem d17690 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 41 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b57 : ¬ v 57 := u10x0 (d17681 v h) (neg2 b27) (neg2 b25) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b75 : v 75 := u9x0 (d17683 v h) b57 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b17 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b122 : v 122 := u8x0 (d17689 v h) b43 b230 b57 (neg2 b27) (neg2 b25) b6 b17
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b26 : ¬ v 26 := u13x0 (d17684 v h) (neg2 b35) (neg2 b41) b230 (neg2 b75) (neg2 b27) (neg2 b25) b118 b6 b70 b17 (neg2 b3) b18
  have b157 : v 157 := u14x0 (d17688 v h) b5 (neg2 b41) b153 b57 (neg2 b27) (neg2 b25) b76 b118 b189 (neg2 b79) b17 (neg2 b3) b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b47 : ¬ v 47 := u4x3 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d17691 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 158 ∨ v 193 ∨ ¬ v 35 ∨ v 26 ∨ ¬ v 121 ∨ v 230 ∨ v 192 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 70 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d17693 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 121 ∨ ¬ v 41 ∨ v 230 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b4 : v 4 := u14x0 (d17691 v h) b158 b193 (neg2 b35) b26 (neg2 b121) b230 b192 (neg2 b27) (neg2 b25) b70 (neg2 b79) (neg2 b3) b18
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d17694 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b57 : ¬ v 57 := u10x0 (d17681 v h) (neg2 b27) (neg2 b25) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b75 : v 75 := u9x0 (d17683 v h) b57 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b17 (neg2 b3)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b122 : v 122 := u8x0 (d17689 v h) b43 b230 b57 (neg2 b27) (neg2 b25) b6 b17
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b5 : v 5 := u11x0 (d17690 v h) (neg2 b41) (neg2 b27) (neg2 b25) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u13x0 (d17693 v h) (neg2 b5) (neg2 b121) (neg2 b41) b230 (neg2 b75) (neg2 b27) (neg2 b25) b6 (neg2 b79) b17 (neg2 b3) b18
  have b194 : v 194 := u5x3 h.g37.c4763 b6 b35 b43 b230
  have b51 : v 51 := u5x3 h.g37.c4769 b6 b35 b43 b230
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  exact u6x6 (d16898 v h) (neg2 b74) b18 (neg2 b194) b190 b192 b193

theorem d17695 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 235 ∨ ¬ v 163 ∨ ¬ v 121 ∨ ¬ v 35 ∨ v 162 ∨ ¬ v 49 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 6 ∨ ¬ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  have b161 : ¬ v 161 := u3x0 h.g26.c3513 (neg2 b91) b51
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d17696 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 80 ∨ ¬ v 122 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 199 ∨ v 41 ∨ v 243 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 118 ∨ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b26 : ¬ v 26 := u12x0 (d17695 v h) b235 (neg2 b163) (neg2 b121) (neg2 b35) b162 (neg2 b49) (neg2 b27) (neg2 b25) b6 (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b4 : v 4 := u13x1 (d17612 v h) b41 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b50 : ¬ v 50 := u4x3 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b53 : v 53 := u8x0 (d9774 v h) (neg2 b244) b89 b51 (neg2 b163) b379 b351 b323
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b29 : ¬ v 29 := u4x1 h.g6.c564 (neg2 b25) (neg2 b49) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g5.c467 (neg2 b20) (neg2 b21) (neg2 b53)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b78 : v 78 := u5x2 h.g20.c2658 b52 b77 (neg2 b91) b80
  exact u5x5 (d17295 v h) b29 (neg2 b78) (neg2 b244) b243 b242

theorem d17697 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 121 ∨ ¬ v 35 ∨ v 196 ∨ ¬ v 49 ∨ ¬ v 199 ∨ v 41 ∨ ¬ v 75 ∨ ¬ v 27 ∨ v 118 ∨ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b4 : v 4 := u13x1 (d17612 v h) b41 b162 (neg2 b75) b26 (neg2 b116) (neg2 b27) b118 b154 b70 (neg2 b79) b17 b18
  have b50 : ¬ v 50 := u4x3 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49)
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b197 : v 197 := u6x5 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  exact u5x5 h.g16.c1898 b34 b37 b70 b71 (neg2 b84)

theorem d17698 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b57 : ¬ v 57 := u10x0 (d17681 v h) (neg2 b27) (neg2 b25) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b75 : v 75 := u9x0 (d17683 v h) b57 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b41 : ¬ v 41 := u10x0 (d17694 v h) (neg2 b27) (neg2 b25) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b35 : v 35 := u5x1 h.g37.c4751 b6 b158 b51 b230
  have b122 : v 122 := u5x1 h.g36.c4694 b6 b158 (neg2 b199) b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b5 : ¬ v 5 := u15x0 (d17697 v h) (neg2 b121) (neg2 b35) b196 (neg2 b49) (neg2 b199) b41 (neg2 b75) (neg2 b27) b118 b6 (neg2 b79) b17 (neg2 b3) b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b80 : v 80 := u17x1 (d17696 v h) b5 (neg2 b122) (neg2 b35) (neg2 b49) (neg2 b199) b41 b243 (neg2 b75) (neg2 b27) (neg2 b25) b118 b6 (neg2 b79) b17 (neg2 b3) b18
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b26 : v 26 := u3x2 h.g23.c3254 (neg2 b121) (neg2 b80)
  exact u12x12 (d17695 v h) (neg2 b26) b235 (neg2 b163) (neg2 b121) (neg2 b35) b162 (neg2 b49) (neg2 b27) (neg2 b25) b6 (neg2 b101) b18

theorem d17699 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 25 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2923 b73 b62 b63 b76
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d17700 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 47 ∨ ¬ v 43 ∨ ¬ v 19 ∨ v 68 ∨ v 153 ∨ ¬ v 21 ∨ v 33 ∨ v 189 ∨ ¬ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g7.c633 (neg2 b35) (neg2 b43) (neg2 b47)
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d17701 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 30 ∨ v 161 ∨ v 71 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 6 ∨ v 189 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2923 b73 b62 b63 b76
  have b41 : ¬ v 41 := u8x0 (d17699 v h) (neg2 b57) (neg2 b14) (neg2 b30) (neg2 b25) b76 b73 (neg2 b3)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b47 : v 47 := u5x3 h.g17.c2156 b41 b45 (neg2 b86) b68
  have b5 : v 5 := u10x0 (d17700 v h) (neg2 b47) (neg2 b43) (neg2 b19) b68 b153 (neg2 b21) b33 b189 (neg2 b106)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b64 : v 64 := u5x4 h.g20.c2880 b58 b61 b70 b63
  have b48 : v 48 := u5x4 h.g17.c2233 b42 b45 (neg2 b86) b71
  exact u4x4 h.g8.c746 (neg2 b43) (neg2 b48) (neg2 b59) (neg2 b64)

theorem d17702 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 127 ∨ v 46 ∨ v 235 ∨ v 230 ∨ v 12 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u5x5 h.g35.c4459 b18 b127 (neg2 b158) (neg2 b194) b235

theorem d17703 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 43 ∨ v 47 ∨ ¬ v 41 ∨ v 235 ∨ v 230 ∨ v 68 ∨ v 153 ∨ ¬ v 21 ∨ v 12 ∨ v 110 ∨ ¬ v 30 ∨ v 197 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 6 ∨ v 189 ∨ ¬ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b26 : ¬ v 26 := u15x0 (d17638 v h) (neg2 b41) b66 b5 b235 b68 (neg2 b21) b153 (neg2 b25) (neg2 b30) b76 b33 b189 (neg2 b2) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b122 : v 122 := u7x0 (d17702 v h) b127 b46 b235 b230 b12 b18
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b199 : v 199 := u5x3 h.g35.c4492 b18 (neg2 b122) b42 b235
  have b72 : v 72 := u5x4 h.g18.c2246 b42 b45 b46 b47
  have b198 : v 198 := u5x3 (d17224 v h) b5 b196 (neg2 b199) b197
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d17704 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 47 ∨ v 46 ∨ v 235 ∨ ¬ v 84 ∨ ¬ v 21 ∨ v 197 ∨ v 71 ∨ v 6 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b72 : v 72 := u5x4 h.g18.c2246 b42 b45 b46 b47
  have b198 : v 198 := u6x4 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b197
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d17705 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 46 ∨ v 235 ∨ v 230 ∨ v 12 ∨ ¬ v 30 ∨ ¬ v 25 ∨ v 6 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b54 : v 54 := u5x3 h.g41.c5528 b12 b122 b46 b230
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b49 : ¬ v 49 := u4x2 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b54)
  exact u4x4 (d7999 v h) b49 b235 b17 b163

theorem d17706 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 235 ∨ v 230 ∨ v 110 ∨ ¬ v 30 ∨ v 197 ∨ v 71 ∨ ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 6 ∨ v 189 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b5 : v 5 := u20x0 (d17703 v h) (neg2 b43) b47 (neg2 b41) b235 b230 b68 b153 (neg2 b21) b12 b110 (neg2 b30) b197 (neg2 b25) b76 b33 b6 b189 (neg2 b101) b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b35 : ¬ v 35 := u13x0 (d17704 v h) (neg2 b5) (neg2 b43) b47 b46 b235 (neg2 b84) (neg2 b21) b197 b71 b6 b70 b18
  have b122 : v 122 := u9x0 (d17705 v h) b46 b235 b230 b12 (neg2 b30) (neg2 b25) b6 b17
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b194 : ¬ v 194 := u5x3 h.g35.c4495 b18 (neg2 b122) b42 b235
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b158 : v 158 := u5x2 h.g37.c4745 b6 b35 b194 b230
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u6x6 (d16890 v h) (neg2 b74) b18 b157 b156 (neg2 b158) b154

theorem d17707 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17698 v h) (neg2 b25) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b71 : ¬ v 71 := u9x1 (d15816 v h) b76 b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b57 : ¬ v 57 := u13x0 (d17701 v h) (neg2 b30) b161 b71 (neg2 b25) b76 b33 b6 b189 b70 b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b41 : ¬ v 41 := u16x0 (d17706 v h) b235 b230 b110 (neg2 b30) b197 b71 (neg2 b25) b76 b33 b6 b189 b70 b17 (neg2 b3) b18
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u5x1 h.g36.c4694 b6 b158 (neg2 b199) b230
  have b35 : v 35 := u5x1 h.g37.c4748 b6 b158 (neg2 b199) b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b26 : v 26 := u5x0 (d17383 v h) (neg2 b122) b271 b272 b270
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u7x2 (d9148 v h) (neg2 b30) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b72 : v 72 := u7x5 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b70
  exact u3x3 h.g23.c3252 (neg2 b121) (neg2 b72) b4

theorem d17708 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 46 ∨ ¬ v 43 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 27 ∨ v 80 ∨ v 68 ∨ v 153 ∨ v 25 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 154 ∨ v 70 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b88 : ¬ v 88 := u5x4 h.g17.c2229 b42 b45 b70 b47
  have b72 : v 72 := u5x4 h.g18.c2246 b42 b45 b46 b47
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d17709 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 43 ∨ v 75 ∨ ¬ v 41 ∨ v 76 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u7x1 (d17677 v h) b75 (neg2 b57) b76 b6 b73 (neg2 b3)
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d17710 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d17711 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 68 ∨ v 153 ∨ v 25 ∨ v 189 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u6x0 (d17710 v h) (neg2 b35) (neg2 b5) (neg2 b27) b153 b189
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17712 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 41 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d17713 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b5 : v 5 := u17x0 (d17708 v h) b46 (neg2 b43) (neg2 b12) b75 (neg2 b27) b80 b68 b153 b25 b76 b33 b189 b154 b70 (neg2 b79) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b194 : v 194 := u5x3 h.g37.c4754 b6 b35 (neg2 b163) b230
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  exact u6x6 (d16898 v h) (neg2 b74) b18 (neg2 b194) b190 b192 b193

theorem d17714 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ ¬ v 57 ∨ v 23 ∨ v 132 ∨ v 26 ∨ v 196 ∨ ¬ v 39 ∨ ¬ v 67 ∨ v 37 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 84 ∨ v 76 ∨ v 6 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b34 : v 34 := u5x0 h.g16.c1898 b37 b70 b71 (neg2 b84)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b55 : v 55 := u5x3 h.g43.c5936 b23 b127 b47 b63
  have b199 : v 199 := u5x3 h.g43.c5930 b23 b127 b47 b63
  have b50 : ¬ v 50 := u4x2 h.g7.c656 (neg2 b34) (neg2 b39) (neg2 b55)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b49 : ¬ v 49 := u4x2 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b55)
  have b51 : ¬ v 51 := u4x2 h.g7.c661 (neg2 b35) (neg2 b39) (neg2 b55)
  have b235 : ¬ v 235 := u6x0 (d12725 v h) b51 (neg2 b67) b5 (neg2 b199) b196
  have b58 : ¬ v 58 := u8x5 (d7563 v h) b235 b127 b50 b18 b17 b49 (neg2 b57)
  exact u5x5 h.g36.c4554 b26 b132 b42 b50 b58

theorem d17715 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 57 ∨ v 23 ∨ ¬ v 36 ∨ v 132 ∨ v 26 ∨ v 196 ∨ ¬ v 39 ∨ ¬ v 67 ∨ v 37 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 84 ∨ v 77 ∨ v 76 ∨ v 6 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u20x0 (d17714 v h) b43 (neg2 b57) b23 b132 b26 b196 (neg2 b39) (neg2 b67) b37 (neg2 b35) b5 (neg2 b41) (neg2 b84) b76 b6 b70 b17 (neg2 b3) b18
  have b59 : v 59 := u8x3 (d17613 v h) (neg2 b12) b43 (neg2 b41) (neg2 b57) b76 b73 (neg2 b3)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59)
  exact u5x5 h.g21.c3004 b60 b77 b62 b63 b80

theorem d17716 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 174 ∨ v 246 ∨ v 210 ∨ ¬ v 36 ∨ v 138 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 84 ∨ v 77 ∨ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43)
  have b46 : v 46 := u5x2 h.g18.c2354 b44 b77 b47 b80
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b139 : v 139 := u9x4 (d11482 v h) (neg2 b69) b210 b174 b246 (neg2 b84) b12 b138 b38
  have b72 : v 72 := u5x4 h.g17.c2228 b42 b45 b70 b47
  exact u3x3 h.g24.c3368 (neg2 b139) (neg2 b72) b12

theorem d17717 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 248 ∨ v 235 ∨ v 23 ∨ v 22 ∨ v 19 ∨ v 127 ∨ ¬ v 41 ∨ v 76 ∨ v 6 ∨ ¬ v 74 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b199 : v 199 := u5x3 h.g43.c5928 b23 b127 b47 b235
  have b311 : v 311 := u5x3 (d16971 v h) b248 b310 (neg2 b74) b309
  exact u3x3 h.g49.c6846 (neg2 b311) (neg2 b199) b19

theorem d17718 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b75 : v 75 := u10x0 (d17713 v h) (neg2 b41) (neg2 b27) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b23 : ¬ v 23 := u4x1 h.g5.c413 (neg2 b20) (neg2 b36) (neg2 b39)
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b43 : ¬ v 43 := u17x0 (d17716 v h) b174 b246 b210 (neg2 b36) b138 (neg2 b11) (neg2 b39) (neg2 b29) (neg2 b35) (neg2 b41) (neg2 b27) b80 (neg2 b84) b77 b70 (neg2 b3)
  have b57 : ¬ v 57 := u22x1 (d17715 v h) b43 b23 (neg2 b36) b132 b26 b196 (neg2 b39) (neg2 b67) b37 (neg2 b35) b5 (neg2 b41) b80 (neg2 b84) b77 b76 b6 b70 b17 (neg2 b3) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b12 : v 12 := u14x0 (d17717 v h) b248 b235 b23 b22 b19 b127 (neg2 b41) b76 b6 (neg2 b74) b17 (neg2 b3) b18
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  have b50 : ¬ v 50 := u4x2 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  exact u5x5 h.g40.c5239 b10 b37 b158 b53 b230

theorem d17719 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 162 ∨ v 198 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b163 : ¬ v 163 := u6x2 (d17171 v h) b6 (neg2 b69) b161 b162 b160
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d17720 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u10x0 (d17713 v h) (neg2 b41) (neg2 b27) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b5 : v 5 := u10x0 (d17718 v h) (neg2 b41) (neg2 b27) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17721 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 75 ∨ v 162 ∨ v 157 ∨ ¬ v 27 ∨ v 25 ∨ v 76 ∨ v 33 ∨ v 6 ∨ v 189 ∨ v 154 ∨ v 70 ∨ ¬ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b23 : ¬ v 23 := u4x1 h.g4.c409 (neg2 b19) (neg2 b35) (neg2 b39)
  exact u5x5 h.g12.c1415 b18 b21 b70 b23 b72

theorem d17722 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 158 ∨ ¬ v 121 ∨ v 228 ∨ v 35 ∨ ¬ v 5 ∨ v 41 ∨ ¬ v 116 ∨ v 6 ∨ ¬ v 101 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b199 : ¬ v 199 := u5x3 h.g37.c4748 b6 b35 b158 b230
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b42 : v 42 := u5x2 h.g35.c4494 b18 (neg2 b122) b199 b58
  have b233 : v 233 := u5x3 (d17274 v h) b6 (neg2 b69) (neg2 b235) b234
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b87 : ¬ v 87 := u3x1 h.g31.c3977 (neg2 b233) b43
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  exact u4x4 (d11926 v h) b41 b87 b86 (neg2 b116)

theorem d17723 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 27 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b41 : ¬ v 41 := u9x0 (d17720 v h) (neg2 b27) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : v 5 := u15x0 (d17721 v h) b75 b162 b157 (neg2 b27) b25 b76 b33 b6 b189 b154 b70 (neg2 b79) b17 b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b58 : v 58 := u12x0 (d17722 v h) b158 (neg2 b121) b228 b35 (neg2 b5) b41 (neg2 b116) b6 (neg2 b101) b17 b18
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u7x2 (d17677 v h) b75 b59 b76 b6 b73 (neg2 b3)
  have b199 : ¬ v 199 := u5x3 h.g37.c4750 b6 b35 b158 b59
  exact u4x4 (d8013 v h) b41 b57 b17 b199

theorem d17724 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 163 ∨ ¬ v 75 ∨ v 162 ∨ v 6 ∨ ¬ v 74 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u6x6 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162 b160

theorem d17725 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u9x0 (d17720 v h) (neg2 b27) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b75 : v 75 := u9x0 (d17723 v h) (neg2 b27) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : v 19 := u7x0 (d17724 v h) (neg2 b163) (neg2 b75) b162 b6 (neg2 b74) (neg2 b69)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17726 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 235 ∨ ¬ v 41 ∨ v 78 ∨ v 27 ∨ v 80 ∨ v 25 ∨ v 76 ∨ v 6 ∨ ¬ v 69 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b8 : ¬ v 8 := u4x0 h.g2.c216 (neg2 b12) (neg2 b20) (neg2 b22)
  have b62 : ¬ v 62 := u4x3 h.g6.c496 (neg2 b20) (neg2 b22) (neg2 b60)
  have b44 : v 44 := u7x1 (d15077 v h) b78 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b59 : v 59 := u5x0 h.g21.c2917 b73 b62 b75 b76
  exact u4x4 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b59) (neg2 b60)

theorem d17727 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 43 ∨ v 248 ∨ v 22 ∨ v 127 ∨ v 230 ∨ v 235 ∨ ¬ v 41 ∨ v 27 ∨ v 80 ∨ ¬ v 84 ∨ v 25 ∨ v 76 ∨ v 6 ∨ ¬ v 101 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b311 : v 311 := u5x3 (d16971 v h) b248 b310 (neg2 b74) b309
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b211 : v 211 := u5x3 (d17251 v h) b12 (neg2 b69) (neg2 b212) b210
  have b163 : v 163 := u5x2 h.g42.c5588 b22 b127 (neg2 b212) b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b38 : v 38 := u3x2 h.g30.c3835 (neg2 b211) (neg2 b84)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u5x5 h.g39.c4992 b8 b36 b158 (neg2 b204) b230

theorem d17728 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 248 ∨ ¬ v 29 ∨ v 5 ∨ v 230 ∨ v 235 ∨ ¬ v 41 ∨ ¬ v 30 ∨ v 27 ∨ v 80 ∨ ¬ v 84 ∨ v 25 ∨ v 76 ∨ v 6 ∨ ¬ v 101 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u18x0 (d17727 v h) b43 b248 b22 b127 b230 b235 (neg2 b41) b27 b80 (neg2 b84) b25 b76 b6 (neg2 b101) b17 (neg2 b3) b18
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b199 : v 199 := u5x3 h.g42.c5603 b22 b127 b46 b235
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b49 : ¬ v 49 := u4x2 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g7.c583 (neg2 b29) (neg2 b30) (neg2 b54)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b52 : ¬ v 52 := u4x2 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b54)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b244 : ¬ v 244 := u5x2 (d9870 v h) b53 b52 (neg2 b168) b49
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d17729 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 41 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b27 : ¬ v 27 := u8x0 (d17725 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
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
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b39 : v 39 := u8x0 (d17656 v h) b66 (neg2 b20) (neg2 b21) (neg2 b84) b77 b78 b33
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b43 : v 43 := u18x0 (d17728 v h) b248 (neg2 b29) b5 b230 b235 (neg2 b41) (neg2 b30) b27 b80 (neg2 b84) b25 b76 b6 (neg2 b101) b17 (neg2 b3) b18
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b72 : v 72 := u5x4 h.g17.c2228 b42 b45 b70 b47
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  exact u6x6 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198 b197

theorem d17730 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 42 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 41 ∨ v 78 ∨ v 80 ∨ ¬ v 84 ∨ v 153 ∨ v 77 ∨ v 76 ∨ v 6 ∨ v 189 ∨ v 70 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17731 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 235 ∨ ¬ v 41 ∨ v 27 ∨ v 80 ∨ ¬ v 84 ∨ v 153 ∨ v 25 ∨ v 76 ∨ v 6 ∨ v 189 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b12 : v 12 := u18x0 (d17730 v h) (neg2 b42) (neg2 b35) (neg2 b5) (neg2 b20) (neg2 b21) (neg2 b41) b78 b80 (neg2 b84) b153 b77 b76 b6 b189 b70 b73 (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b8 : ¬ v 8 := u4x0 h.g2.c216 (neg2 b12) (neg2 b20) (neg2 b22)
  exact u5x5 h.g11.c1225 b8 (neg2 b69) b78 b14 b80

theorem d17732 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u8x0 (d17725 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b5 : v 5 := u9x0 (d17729 v h) (neg2 b41) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u16x0 (d17731 v h) (neg2 b5) b235 (neg2 b41) b27 b80 (neg2 b84) b153 b25 b76 b6 b189 b70 b17 (neg2 b3) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17733 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 75 ∨ v 41 ∨ v 27 ∨ v 25 ∨ v 76 ∨ v 6 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b59 : ¬ v 59 := u7x4 (d12467 v h) (neg2 b74) b5 b77 (neg2 b19) b80 b78
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  exact u7x7 (d17677 v h) b75 b59 (neg2 b57) b76 b6 b73 (neg2 b3)

theorem d17734 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 58 ∨ v 34 ∨ ¬ v 5 ∨ v 75 ∨ v 162 ∨ v 41 ∨ v 161 ∨ v 76 ∨ v 6 ∨ ¬ v 101 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b163 : ¬ v 163 := u6x2 (d17171 v h) b6 (neg2 b69) b161 b162 b160
  have b199 : v 199 := u5x3 h.g35.c4503 b18 b34 b163 b58
  have b50 : v 50 := u5x3 h.g35.c4509 b18 b34 b163 b58
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  exact u4x4 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49) (neg2 b54)

end Cached8101.EightSquare
