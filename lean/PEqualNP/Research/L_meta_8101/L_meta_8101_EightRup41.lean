import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup40

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20307 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 156 ∨ v 161 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20308 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b79 : v 79 := u4x0 (d20304 v h) (neg2 b26) b41 b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b43 : v 43 := u4x0 (d20303 v h) (neg2 b26) b41 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b75 : v 75 := u5x0 (d20306 v h) (neg2 b5) (neg2 b26) b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1243 b8 (neg2 b69) b12 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b88 : v 88 := u5x0 (d20307 v h) b156 b161 b41 b18
  have b230 : ¬ v 230 := u5x1 (d17096 v h) b42 (neg2 b88) b376 b377
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d20309 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b79 : v 79 := u4x0 (d20304 v h) (neg2 b26) b41 b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b5 : ¬ v 5 := u4x0 (d20308 v h) (neg2 b26) b41 b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b75 : v 75 := u4x0 (d7889 v h) b76 b11 b5
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b35 : ¬ v 35 := u11x4 (d18171 v h) b5 (neg2 b79) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b42 : ¬ v 42 := u11x1 (d18402 v h) (neg2 b30) (neg2 b88) (neg2 b26) b210 b246 b22 (neg2 b25) (neg2 b101) (neg2 b3) b18
  have b230 : ¬ v 230 := u5x1 (d17096 v h) b42 (neg2 b88) b376 b377
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d20310 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u3x0 (d20309 v h) b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d20311 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u3x0 (d20309 v h) b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b76 : ¬ v 76 := u3x0 (d20310 v h) b41 b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : v 88 := u5x0 (d20307 v h) b156 b161 b41 b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b94 : ¬ v 94 := u4x1 (d17329 v h) b57 b327 b328
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b255 : v 255 := u4x3 (d17312 v h) b93 (neg2 b256) b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b187 : ¬ v 187 := u3x0 h.g28.c3680 (neg2 b95) b57
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  exact u4x4 (d17216 v h) b90 b188 b187 (neg2 b189)

theorem d20312 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u3x0 (d20309 v h) b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b75 : v 75 := u3x0 (d20311 v h) b41 b18
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b76 : ¬ v 76 := u3x0 (d20310 v h) b41 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b70 : v 70 := u9x5 (d18288 v h) b72 b26 (neg2 b75) (neg2 b79) (neg2 b25) (neg2 b74) (neg2 b17) b18
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b43 : v 43 := u10x7 (d18610 v h) b77 b8 b80 b35 (neg2 b5) b78 (neg2 b6) b27 (neg2 b70)
  exact u7x7 (d18202 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6) (neg2 b69)

theorem d20313 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b26 : ¬ v 26 := u3x0 (d20309 v h) b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b76 : ¬ v 76 := u3x0 (d20310 v h) b41 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b75 : v 75 := u3x0 (d20311 v h) b41 b18
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b5 : ¬ v 5 := u3x0 (d20312 v h) b41 b18
  have b35 : ¬ v 35 := u11x4 (d18171 v h) b5 (neg2 b79) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b72 : ¬ v 72 := u8x0 (d18136 v h) b176 b210 b246 b138 b12 (neg2 b69) b81
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b37 : v 37 := u8x1 (d18137 v h) b5 (neg2 b79) b27 (neg2 b83) b19 (neg2 b106) b33
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d20314 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 76 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b19 : v 19 := u8x0 (d20230 v h) b161 b233 b197 b125 (neg2 b76) b6 b18
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b189 : ¬ v 189 := u6x4 (d17594 v h) b25 b188 b116 b33 (neg2 b79)
  exact u6x6 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b30) (neg2 b2) b189

theorem d20315 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 79 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 25 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b80 : v 80 := u7x0 (d18224 v h) (neg2 b20) b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b189 : v 189 := u6x4 (d19106 v h) (neg2 b27) (neg2 b42) (neg2 b29) (neg2 b2) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  exact u4x4 (d19514 v h) b53 b9 b45 b37

theorem d20316 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 43 ∨ ¬ v 83 ∨ ¬ v 27 ∨ v 157 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  exact u4x4 (d19531 v h) b35 b5 (neg2 b199) b43

theorem d20317 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 42 ∨ v 67 ∨ ¬ v 83 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b19 : v 19 := u5x1 (d20168 v h) b87 (neg2 b76) b85 b18
  have b162 : v 162 := u6x4 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b160
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  exact u8x8 (d18024 v h) b68 b66 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33

theorem d20318 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 76 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20314 v h) (neg2 b76) b25 b6 (neg2 b26) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b42 : ¬ v 42 := u7x0 (d20315 v h) b79 (neg2 b27) (neg2 b76) b25 (neg2 b26) b18
  have b261 : ¬ v 261 := u10x0 (d20317 v h) b42 b67 (neg2 b83) b5 (neg2 b27) (neg2 b76) b25 b6 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b43 : v 43 := u7x1 (d20316 v h) (neg2 b158) (neg2 b83) (neg2 b27) b157 (neg2 b26) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  exact u6x6 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198 b197

theorem d20319 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 79 ∨ v 66 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : ¬ v 80 := u5x4 h.g13.c1576 b25 b29 b66 (neg2 b79)
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  exact u8x8 (d18153 v h) b80 b78 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20320 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b189 : v 189 := u6x4 (d19106 v h) (neg2 b27) (neg2 b42) (neg2 b29) (neg2 b2) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b156 : ¬ v 156 := u13x0 (d20157 v h) b126 b198 b234 b162 b19 b118 b43 (neg2 b26) (neg2 b27) b121 b6 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b194 : v 194 := u5x3 h.g40.c5234 b10 b37 b158 (neg2 b244)
  exact u6x6 (d16898 v h) (neg2 b74) b18 (neg2 b194) b190 b192 b193

theorem d20322 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b71 : v 71 := u5x3 h.g12.c1410 b18 b21 b70 (neg2 b76)
  have b23 : v 23 := u5x3 h.g12.c1425 b18 b21 (neg2 b74) (neg2 b76)
  have b4 : v 4 := u4x2 (d20236 v h) (neg2 b71) (neg2 b76) b18
  have b39 : ¬ v 39 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35)
  have b72 : v 72 := u5x4 h.g16.c1903 b34 b37 b70 b39
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d20323 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u7x0 (d20322 v h) (neg2 b29) (neg2 b27) (neg2 b76) b6 (neg2 b26) b18
  have b71 : ¬ v 71 := u5x0 (d20264 v h) b19 (neg2 b76) b6 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b42 : ¬ v 42 := u8x0 (d20320 v h) b43 (neg2 b29) (neg2 b27) (neg2 b76) b6 (neg2 b26) b18
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b72 : v 72 := u7x0 (d15682 v h) b71 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  exact u10x10 (d18319 v h) (neg2 b72) b42 b197 b233 b125 b124 b196 b6 (neg2 b69) b18

theorem d20324 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20314 v h) (neg2 b76) b25 b6 (neg2 b26) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b79 : v 79 := u6x0 (d20318 v h) (neg2 b76) b25 b6 (neg2 b26) b18
  have b29 : v 29 := u5x0 (d20319 v h) (neg2 b79) b66 b25 b18
  have b19 : ¬ v 19 := u7x0 (d20322 v h) (neg2 b29) (neg2 b27) (neg2 b76) b6 (neg2 b26) b18
  have b71 : ¬ v 71 := u5x0 (d20264 v h) b19 (neg2 b76) b6 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b43 : v 43 := u7x0 (d20323 v h) (neg2 b29) (neg2 b27) (neg2 b76) b6 (neg2 b26) b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b48 : v 48 := u5x4 h.g17.c2224 b42 b45 b70 b71
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c550 (neg2 b27) (neg2 b43) (neg2 b48)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u5x2 (d17156 v h) b16 (neg2 b69) b147 b146
  have b256 : ¬ v 256 := u5x2 (d17317 v h) b16 (neg2 b69) b254 b255
  exact u8x8 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183 b16

theorem d20325 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 76 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  exact u6x6 (d17590 v h) (neg2 b80) b187 b115 b25 b33 (neg2 b189)

theorem d20326 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ v 79 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b76 : ¬ v 76 := u5x0 (d20324 v h) b25 b6 (neg2 b26) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b80 : v 80 := u7x0 (d18224 v h) (neg2 b20) b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b27 : v 27 := u5x0 (d20325 v h) b76 b25 b6 b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b189 : v 189 := u6x4 (d19106 v h) (neg2 b27) (neg2 b42) (neg2 b29) (neg2 b2) (neg2 b26)
  have b72 : ¬ v 72 := u6x1 (d20186 v h) b4 b43 (neg2 b75) b6 b18
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u5x5 h.g16.c1900 b34 b37 b70 (neg2 b83) b72

theorem d20327 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 42 ∨ ¬ v 75 ∨ v 79 ∨ v 76 ∨ v 77 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b72 : ¬ v 72 := u8x0 (d18289 v h) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)
  have b46 : v 46 := u5x2 h.g18.c2349 b44 b77 b79 (neg2 b88)
  have b71 : v 71 := u7x1 (d15682 v h) b72 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  exact u5x5 h.g11.c1159 b6 (neg2 b69) b12 (neg2 b71) b76

theorem d20328 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 79 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b80 : v 80 := u7x0 (d18224 v h) (neg2 b20) b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b76 : ¬ v 76 := u5x0 (d20324 v h) b25 b6 (neg2 b26) b18
  have b27 : v 27 := u5x0 (d20325 v h) b76 b25 b6 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b42 : ¬ v 42 := u7x0 (d20326 v h) b43 b79 b25 b6 (neg2 b26) b18
  have b19 : v 19 := u8x0 (d20327 v h) b42 (neg2 b75) b79 b76 b77 b6 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b24 : v 24 := u5x4 h.g12.c1423 b18 b21 (neg2 b74) (neg2 b75)
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  exact u4x4 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35) (neg2 b40)

theorem d20329 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u5x0 (d20324 v h) b25 b6 (neg2 b26) b18
  have b27 : v 27 := u5x0 (d20325 v h) b76 b25 b6 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b43 : v 43 := u6x0 (d20328 v h) b79 b25 b6 (neg2 b26) b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b75 : v 75 := u6x0 (d20180 v h) (neg2 b43) (neg2 b27) (neg2 b26) b76 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  exact u8x8 (d20327 v h) b19 b42 (neg2 b75) b79 b76 b77 b6 b18

theorem d20330 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 43 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b76 : ¬ v 76 := u5x0 (d20324 v h) b25 b6 (neg2 b26) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u5x0 (d20325 v h) b76 b25 b6 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b79 : v 79 := u5x0 (d20329 v h) b25 b6 (neg2 b26) b18
  have b29 : v 29 := u5x0 (d20319 v h) (neg2 b79) b66 b25 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b72 : ¬ v 72 := u6x1 (d20186 v h) b4 b43 (neg2 b75) b6 b18
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b35 : ¬ v 35 := u15x1 (d20178 v h) b4 (neg2 b88) b233 b197 (neg2 b21) (neg2 b75) b43 b196 (neg2 b27) (neg2 b26) b76 b6 b25 b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d20331 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 42 ∨ ¬ v 75 ∨ v 43 ∨ v 5 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d20332 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b76 : ¬ v 76 := u5x0 (d20324 v h) b25 b6 (neg2 b26) b18
  have b27 : v 27 := u5x0 (d20325 v h) b76 b25 b6 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b79 : v 79 := u5x0 (d20329 v h) b25 b6 (neg2 b26) b18
  have b29 : v 29 := u5x0 (d20319 v h) (neg2 b79) b66 b25 b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b4 : v 4 := u6x0 (d20330 v h) b43 b25 b6 (neg2 b26) b18
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b19 : v 19 := u7x0 (d20331 v h) b42 (neg2 b75) b43 b5 b6 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b72 : v 72 := u5x4 h.g12.c1412 b18 b21 b70 (neg2 b75)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  exact u2x2 (d16338 v h) (neg2 b189) (neg2 b275)

theorem d20333 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b76 : ¬ v 76 := u5x0 (d20324 v h) b25 b6 (neg2 b26) b18
  have b27 : v 27 := u5x0 (d20325 v h) b76 b25 b6 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b79 : v 79 := u5x0 (d20329 v h) b25 b6 (neg2 b26) b18
  have b29 : v 29 := u5x0 (d20319 v h) (neg2 b79) b66 b25 b18
  have b43 : v 43 := u5x0 (d20332 v h) b25 b6 (neg2 b26) b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b75 : v 75 := u6x0 (d20180 v h) (neg2 b43) (neg2 b27) (neg2 b26) b76 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b71 : v 71 := u5x3 h.g17.c2223 b42 b45 b70 (neg2 b88)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u10x10 (d18353 v h) b196 b19 b18 b261 b22 (neg2 b75) b5 b6 (neg2 b74) (neg2 b3)

theorem d20334 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 42 ∨ v 4 ∨ ¬ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b72 : v 72 := u7x0 (d15682 v h) b71 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b48 : v 48 := u5x4 h.g17.c2224 b42 b45 b70 b71
  have b27 : v 27 := u9x2 (d17997 v h) (neg2 b48) (neg2 b25) (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  exact u10x10 (d18319 v h) (neg2 b72) b42 b197 b233 b125 b124 b196 b6 (neg2 b69) b18

theorem d20335 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u4x0 (d20333 v h) b6 (neg2 b26) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b76 : ¬ v 76 := u6x0 (d20334 v h) b42 b4 (neg2 b25) b6 b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : ¬ v 46 := u8x0 (d17941 v h) (neg2 b25) b27 b76 (neg2 b41) b6 b73 (neg2 b3)
  have b47 : ¬ v 47 := u9x0 (d17942 v h) (neg2 b25) b27 (neg2 b69) b76 (neg2 b41) b6 b73 (neg2 b3)
  have b75 : v 75 := u7x0 (d18397 v h) (neg2 b25) b27 b6 b73 b76 (neg2 b3)
  have b88 : ¬ v 88 := u10x0 (d18407 v h) (neg2 b26) (neg2 b25) b27 b6 (neg2 b74) b81 b76 (neg2 b3) b18
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b19 : v 19 := u7x2 (d18339 v h) b88 (neg2 b75) b6 b154 (neg2 b74) b18
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d20336 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b25 : v 25 := u4x0 (d20333 v h) b6 (neg2 b26) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b76 : ¬ v 76 := u6x0 (d20334 v h) b42 b4 (neg2 b25) b6 b18
  have b27 : v 27 := u4x0 (d20335 v h) b6 (neg2 b26) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b75 : v 75 := u8x1 (d17682 v h) (neg2 b41) (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  exact u7x7 (d20331 v h) b19 b42 (neg2 b75) b43 b5 b6 b18

theorem d20337 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 189 ∨ v 187 ∨ v 115 ∨ v 5 ∨ v 25 ∨ ¬ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b51 : v 51 := u4x2 (d19530 v h) b35 b43 b5
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b78 : v 78 := u8x1 (d18153 v h) b80 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  exact u5x5 (d17223 v h) b25 (neg2 b78) b188 b187 (neg2 b189)

theorem d20338 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 76 ∨ v 25 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b6 : v 6 := u3x0 (d20336 v h) (neg2 b26) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b27 : v 27 := u7x0 (d20202 v h) b75 b86 (neg2 b26) (neg2 b6) b25 b18
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x1 (d20315 v h) (neg2 b42) (neg2 b27) (neg2 b76) b25 (neg2 b26) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u5x0 (d20319 v h) (neg2 b79) b66 b25 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b189 : v 189 := u6x4 (d19106 v h) (neg2 b27) (neg2 b42) (neg2 b29) (neg2 b2) (neg2 b26)
  have b35 : v 35 := u8x0 (d20337 v h) (neg2 b189) b187 b115 b5 b25 (neg2 b6) b18
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  have b53 : v 53 := u4x0 (d19514 v h) b9 b45 b37
  have b78 : v 78 := u8x1 (d18153 v h) b80 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d20339 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 25 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20336 v h) (neg2 b26) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b27 : v 27 := u7x0 (d20202 v h) b75 b86 (neg2 b26) (neg2 b6) b25 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b42 : ¬ v 42 := u5x0 (d20338 v h) (neg2 b76) b25 (neg2 b26) b18
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d20340 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 42 ∨ v 5 ∨ v 76 ∨ v 43 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  exact u4x4 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42) (neg2 b46)

theorem d20341 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 5 ∨ ¬ v 27 ∨ v 76 ∨ v 25 ∨ ¬ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b162 : v 162 := u5x3 (d17168 v h) b5 (neg2 b163) b161 b160
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b67 : v 67 := u7x0 (d17793 v h) b68 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b189 : v 189 := u8x5 (d18187 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b187 : ¬ v 187 := u2x0 (d16348 v h) (neg2 b67)
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b78 : v 78 := u8x1 (d18153 v h) b80 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  exact u5x5 (d17223 v h) b25 (neg2 b78) b188 b187 (neg2 b189)

theorem d20342 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u3x0 (d20336 v h) (neg2 b26) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b76 : ¬ v 76 := u4x0 (d20339 v h) b25 (neg2 b26) b18
  have b27 : v 27 := u7x0 (d20205 v h) b76 b86 (neg2 b26) (neg2 b6) b25 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b75 : ¬ v 75 := u7x0 (d20341 v h) b5 (neg2 b27) b76 b25 (neg2 b6) b18
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b42 : ¬ v 42 := u6x1 (d20340 v h) b75 b5 b76 b43 b18
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b58 : v 58 := u5x4 h.g35.c4473 b18 b127 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d20343 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b25 : v 25 := u3x0 (d20342 v h) (neg2 b26) b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20336 v h) (neg2 b26) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d20344 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : v 6 := u3x0 (d20336 v h) (neg2 b26) b18
  have b25 : v 25 := u3x0 (d20342 v h) (neg2 b26) b18
  have b76 : ¬ v 76 := u3x0 (d20343 v h) (neg2 b26) b18
  have b75 : v 75 := u7x2 (d18121 v h) (neg2 b25) (neg2 b41) (neg2 b6) b73 b76 (neg2 b3)
  exact u8x8 (d18169 v h) (neg2 b41) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18

theorem d20345 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 43 ∨ v 19 ∨ ¬ v 83 ∨ ¬ v 76 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b163 : ¬ v 163 := u6x2 (d17171 v h) b6 (neg2 b69) b161 b162 b160
  have b125 : v 125 := u8x4 (d20230 v h) b19 b161 b233 b197 (neg2 b76) b6 b18
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u6x6 (d16890 v h) (neg2 b74) b18 b157 b156 (neg2 b158) b154

theorem d20346 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 37 ∨ v 45 ∨ ¬ v 21 ∨ v 188 ∨ ¬ v 115 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b189 : v 189 := u4x3 (d19515 v h) b37 b45 b9
  have b53 : v 53 := u4x0 (d19514 v h) b9 b45 b37
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d20347 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 37 ∨ v 4 ∨ ¬ v 76 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b158 : ¬ v 158 := u9x1 (d18374 v h) b34 b18 b121 b26 b25 (neg2 b74) b118 (neg2 b3)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d20348 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 42 ∨ ¬ v 76 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b35 : v 35 := u7x0 (d20345 v h) b43 b19 (neg2 b83) (neg2 b76) b6 b18
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u9x0 (d20346 v h) b37 b45 (neg2 b21) b188 (neg2 b115) (neg2 b78) b25 (neg2 b17)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b34 : v 34 := u6x0 (d20347 v h) b37 b4 (neg2 b76) b25 b18
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b48 : ¬ v 48 := u7x1 (d19126 v h) (neg2 b42) b37 (neg2 b34) b67 b66 (neg2 b41)
  have b68 : v 68 := u8x0 (d18024 v h) b66 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b46 : v 46 := u5x2 h.g18.c2269 b43 b73 b75 b48
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  exact u4x4 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42) (neg2 b46)

theorem d20349 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ v 198 ∨ v 162 ∨ v 196 ∨ ¬ v 83 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d20350 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 76 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b43 : v 43 := u6x0 (d20348 v h) (neg2 b42) (neg2 b76) b25 b6 b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b35 : v 35 := u8x0 (d20349 v h) b5 b198 b162 b196 (neg2 b83) b6 b18
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u6x6 (d20347 v h) b34 b37 b4 (neg2 b76) b25 b18

theorem d20352 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 76 ∨ ¬ v 78 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b71 : v 71 := u5x3 h.g12.c1410 b18 b21 b70 (neg2 b76)
  have b23 : v 23 := u5x3 h.g12.c1425 b18 b21 (neg2 b74) (neg2 b76)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b27)
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u6x5 (d17126 v h) b8 (neg2 b69) b131 b130 b129
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  exact u5x5 h.g43.c6009 b31 b132 b47 b204 b240

theorem d20353 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u5x0 (d20350 v h) (neg2 b76) b25 b6 b18
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b19 : ¬ v 19 := u7x0 (d20352 v h) (neg2 b29) (neg2 b80) (neg2 b76) (neg2 b78) b70 b18
  have b71 : ¬ v 71 := u5x0 (d20264 v h) b19 (neg2 b76) b6 b18
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b72 : v 72 := u7x0 (d15682 v h) b71 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u6x5 (d17126 v h) b8 (neg2 b69) b131 b130 b129
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20354 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 21 ∨ v 43 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b122 : v 122 := u10x0 (d18389 v h) b127 b43 (neg2 b75) b26 b25 b6 (neg2 b74) (neg2 b3) b18
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b79 : v 79 := u7x0 (d18386 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b168 : v 168 := u5x2 h.g36.c4555 b26 (neg2 b122) b204 b240
  have b167 : v 167 := u6x3 (d17181 v h) b8 (neg2 b69) (neg2 b168) b165 b166
  have b36 : v 36 := u3x2 h.g26.c3553 (neg2 b167) (neg2 b84)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  exact u5x5 (d17223 v h) b25 (neg2 b78) b188 b187 (neg2 b189)

theorem d20355 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 43 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b19 : v 19 := u6x0 (d20354 v h) (neg2 b21) b43 b25 b6 b18
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b79 : ¬ v 79 := u5x3 h.g14.c1665 b26 b29 (neg2 b78) b72
  have b80 : ¬ v 80 := u4x1 (d19179 v h) (neg2 b78) b29 b25
  exact u7x7 (d18386 v h) b79 b80 b26 b25 (neg2 b74) (neg2 b3) b18

theorem d20356 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 72 ∨ ¬ v 75 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  exact u8x8 (d18289 v h) (neg2 b72) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)

theorem d20357 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 75 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d20358 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b72 : v 72 := u5x0 (d20355 v h) b43 b25 b6 b18
  have b4 : v 4 := u6x0 (d20186 v h) (neg2 b72) b43 (neg2 b75) b6 b18
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b19 : v 19 := u5x0 (d20356 v h) (neg2 b72) (neg2 b75) b6 b18
  have b80 : ¬ v 80 := u3x0 (d20357 v h) (neg2 b75) b18
  have b79 : v 79 := u7x0 (d18386 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u6x5 (d17126 v h) b8 (neg2 b69) b131 b130 b129
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20359 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 42 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u4x0 (d20358 v h) b25 b6 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b75 : ¬ v 75 := u3x1 (d20357 v h) (neg2 b80) b18
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b58 : ¬ v 58 := u8x0 (d18304 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d18303 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b88 : ¬ v 88 := u5x4 h.g19.c2403 b44 b45 b46 b79
  have b48 : v 48 := u5x4 h.g19.c2404 b44 b45 b46 b79
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b158 : ¬ v 158 := u5x2 h.g35.c4464 b18 b127 b50 b58
  have b71 : ¬ v 71 := u8x0 (d18318 v h) b4 b88 b160 b6 b154 (neg2 b74) b18
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b21 : v 21 := u5x1 h.g13.c1429 b18 b22 b71 b24
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u6x6 (d20242 v h) (neg2 b20) b230 b194 b158 (neg2 b21) b18

theorem d20360 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 42 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b79 : v 79 := u5x0 (d20359 v h) (neg2 b42) b25 b6 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b43 : v 43 := u4x0 (d20358 v h) b25 b6 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b58 : ¬ v 58 := u8x0 (d18304 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d18303 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b158 : ¬ v 158 := u5x2 h.g35.c4464 b18 b127 b50 b58
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b189 : ¬ v 189 := u5x4 (d17223 v h) b25 (neg2 b78) b188 b187
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b33 : v 33 := u6x1 (d18413 v h) (neg2 b74) b76 b189 (neg2 b3) b18
  exact u4x4 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d20361 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b43 : v 43 := u4x0 (d20358 v h) b25 b6 b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b79 : v 79 := u5x0 (d20359 v h) (neg2 b42) b25 b6 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b75 : v 75 := u5x0 (d20360 v h) (neg2 b42) b25 b6 b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b35 : v 35 := u7x1 (d12483 v h) (neg2 b84) b197 b161 b160 b196 b5
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  exact u5x5 (d17223 v h) b25 (neg2 b78) b188 b187 (neg2 b189)

theorem d20362 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 75 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u4x0 (d20358 v h) b25 b6 b18
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  exact u6x6 (d17759 v h) b75 b35 b76 (neg2 b33) b6 b73

theorem d20363 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 189 ∨ v 33 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  exact u3x3 h.g28.c3678 (neg2 b187) (neg2 b83) b33

theorem d20364 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u4x0 (d20358 v h) b25 b6 b18
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b33 : ¬ v 33 := u5x0 (d20362 v h) b75 b25 b6 b18
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b79 : v 79 := u5x0 (d20363 v h) (neg2 b189) b33 b25 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d20365 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b76 : ¬ v 76 := u4x0 (d20353 v h) b25 b6 b18
  have b43 : v 43 := u4x0 (d20358 v h) b25 b6 b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u4x0 (d20361 v h) b25 b6 b18
  have b75 : v 75 := u4x0 (d20364 v h) b25 b6 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b80 : ¬ v 80 := u3x0 (d20357 v h) (neg2 b75) b18
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b72 : ¬ v 72 := u5x1 (d20356 v h) b19 (neg2 b75) b6 b18
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b79 : v 79 := u8x3 (d20327 v h) b19 b42 (neg2 b75) b76 b77 b6 b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b71 : v 71 := u7x1 (d15682 v h) b72 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u6x5 (d17126 v h) b8 (neg2 b69) b131 b130 b129
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d20366 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b25 : v 25 := u3x0 (d20365 v h) b6 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b71 : ¬ v 71 := u5x0 (d20264 v h) b19 (neg2 b76) b6 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b80 : ¬ v 80 := u5x4 h.g14.c1663 b26 b29 (neg2 b78) b71
  exact u7x7 (d15471 v h) (neg2 b41) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)

theorem d20367 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b25 : v 25 := u3x0 (d20365 v h) b6 b18
  have b76 : ¬ v 76 := u3x0 (d20366 v h) b6 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u8x1 (d17682 v h) (neg2 b41) (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b80 : ¬ v 80 := u3x0 (d20357 v h) (neg2 b75) b18
  have b72 : ¬ v 72 := u5x1 (d20356 v h) b19 (neg2 b75) b6 b18
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b79 : ¬ v 79 := u9x3 (d18288 v h) b72 b26 (neg2 b75) (neg2 b25) b70 (neg2 b74) (neg2 b17) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : ¬ v 12 := u7x1 (d15471 v h) (neg2 b41) b80 b79 b77 (neg2 b3) (neg2 b17)
  exact u5x5 h.g12.c1264 b8 b10 b12 b79 b80

theorem d20368 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 42 ∨ ¬ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b70 : ¬ v 70 := u5x1 (d14912 v h) (neg2 b110) (neg2 b74) (neg2 b3) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : ¬ v 75 := u3x1 (d20259 v h) (neg2 b76) b18
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b58 : ¬ v 58 := u4x3 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b57)
  have b12 : ¬ v 12 := u7x1 (d17889 v h) (neg2 b57) (neg2 b41) b75 (neg2 b6) b73 (neg2 b3)
  have b61 : ¬ v 61 := u4x3 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57)
  have b72 : ¬ v 72 := u5x4 h.g11.c1211 b8 b77 b12 b79
  exact u5x5 h.g20.c2872 b58 b61 b70 b71 b72

theorem d20369 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 76 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b57 : ¬ v 57 := u4x0 (d20368 v h) (neg2 b42) (neg2 b76) b18
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b37 : ¬ v 37 := u12x1 (d17800 v h) (neg2 b21) (neg2 b29) (neg2 b80) b8 (neg2 b83) b165 b57 (neg2 b20) (neg2 b78) b25 (neg2 b69)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : v 194 := u5x3 h.g40.c5251 b10 b37 b45 b230
  have b53 : v 53 := u5x3 h.g40.c5257 b10 b37 b45 b230
  have b192 : v 192 := u6x4 (d16898 v h) (neg2 b74) b18 (neg2 b194) b190 b193
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d20370 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 10 ∨ ¬ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b70 : ¬ v 70 := u5x1 (d14912 v h) (neg2 b110) (neg2 b74) (neg2 b3) (neg2 b17)
  have b71 : v 71 := u5x3 h.g12.c1410 b18 b21 b70 (neg2 b76)
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d20371 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b42 : ¬ v 42 := u4x0 (d20369 v h) (neg2 b76) b25 b18
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b21 : v 21 := u4x0 (d20370 v h) b10 (neg2 b76) b18
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u6x5 (d17126 v h) b8 (neg2 b69) b131 b130 b129
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20372 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 75 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b76 : ¬ v 76 := u3x0 (d20371 v h) b25 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b153 : ¬ v 153 := u4x3 (d8037 v h) b25 b57 b49
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b16 : v 16 := u5x4 h.g12.c1266 b8 b10 b12 b79
  have b189 : ¬ v 189 := u5x4 (d17223 v h) b25 (neg2 b78) b188 b187
  exact u6x6 (d20212 v h) b189 b153 (neg2 b16) b76 (neg2 b6) b18

theorem d20373 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b76 : ¬ v 76 := u3x0 (d20371 v h) b25 b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b153 : ¬ v 153 := u4x3 (d8037 v h) b25 b57 b49
  have b79 : v 79 := u4x0 (d20372 v h) b75 b25 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b189 : v 189 := u7x0 (d20214 v h) b153 b80 b76 (neg2 b6) b77 b18
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  exact u5x5 (d17223 v h) b25 (neg2 b78) b188 b187 (neg2 b189)

theorem d20374 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b76 : ¬ v 76 := u3x0 (d20371 v h) b25 b18
  have b75 : v 75 := u3x0 (d20373 v h) b25 b18
  have b5 : v 5 := u7x1 (d20341 v h) (neg2 b75) (neg2 b27) b76 b25 (neg2 b6) b18
  have b80 : ¬ v 80 := u3x0 (d20357 v h) (neg2 b75) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b116 : v 116 := u7x1 (d18368 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b79 : v 79 := u7x0 (d18386 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b37 : ¬ v 37 := u14x1 (d18216 v h) (neg2 b41) b26 b4 (neg2 b116) (neg2 b27) (neg2 b79) (neg2 b75) (neg2 b6) (neg2 b74) b118 b76 (neg2 b3) b18
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b189 : v 189 := u4x3 (d19515 v h) b37 b45 b9
  have b53 : v 53 := u4x0 (d19514 v h) b9 b45 b37
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d20375 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b41 : v 41 := u2x0 (d20313 v h) b18
  have b26 : ¬ v 26 := u2x0 (d20344 v h) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b6 : v 6 := u2x0 (d20367 v h) b18
  have b25 : v 25 := u2x0 (d20374 v h) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18153 v h) b78 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d20376 (v : Nat → Prop) (h : Inputs v) : v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected z
  have b74 : v 74 := u2x0 (d20155 v h) b18
  exact u2x2 (d20375 v h) (neg2 b74) b18

theorem d20377 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d20378 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 22 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c431 (neg2 b18) (neg2 b22) (neg2 b42) (neg2 b46)

theorem d20380 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d20381 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d20383 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 17 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d20384 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d20385 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d20386 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d20387 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 42 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b42) (neg2 b48)

theorem d20388 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42) (neg2 b47)

theorem d20389 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 13 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d20390 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d20391 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 23 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c460 (neg2 b18) (neg2 b23) (neg2 b50) (neg2 b55)

theorem d20392 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 16 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d20393 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 24 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d20394 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 58 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58) (neg2 b64)

theorem d20395 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d20396 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 22 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b50) (neg2 b54)

theorem d20397 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 50 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d20398 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d20399 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 22 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34) (neg2 b38)

theorem d20400 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 23 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b34) (neg2 b39)

theorem d20401 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 56 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50) (neg2 b56)

theorem d20402 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d20403 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d20404 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d20406 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58) (neg2 b61)

theorem d20407 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d20408 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 23 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b26) (neg2 b31)

theorem d20409 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b26) (neg2 b30)

theorem d20410 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 26 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26) (neg2 b28)

theorem d20411 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 20 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d20412 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 42 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42) (neg2 b44)

theorem d20413 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d20414 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d20415 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d20416 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c205 (neg2 b4) (neg2 b8) (neg2 b18) (neg2 b20)

theorem d20417 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d20418 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 23 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b58) (neg2 b63)

theorem d20419 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18) (neg2 b19)

theorem d20420 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 14 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18) (neg2 b23)

theorem d20421 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 58 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b58) (neg2 b62)

theorem d20422 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 67 ∨ v 68 ∨ v 17 ∨ v 33 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d20423 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d20424 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 24 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b34) (neg2 b40)

theorem d20425 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18) (neg2 b21)

theorem d20426 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 4 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d20427 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 70 ∨ v 71 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u7x7 (d9453 v h) (neg2 b20) (neg2 b44) b71 b72 b70 (neg2 b36) (neg2 b18)

theorem d20428 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 2 ∨ v 153 ∨ v 189 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u6x6 (d19602 v h) (neg2 b34) (neg2 b2) (neg2 b18) b153 b189 (neg2 b21)

theorem d20430 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 235 ∨ ¬ v 36 ∨ v 127 ∨ v 199 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u7x7 (d10259 v h) (neg2 b37) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199

theorem d20431 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 (d10305 v h) (neg2 b19) (neg2 b34) b5 (neg2 b18)

theorem d20434 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 204 ∨ ¬ v 17 ∨ v 41 ∨ v 132 ∨ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u7x7 (d10060 v h) b204 (neg2 b17) b41 b240 b132 (neg2 b18) (neg2 b158)

theorem d20445 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 9 ∨ v 20 ∨ ¬ v 6 ∨ v 7 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u11x11 (d12539 v h) (neg2 b12) b20 b7 b79 b9 (neg2 b18) (neg2 b73) (neg2 b3) (neg2 b2) (neg2 b6) (neg2 b5)

theorem d20456 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 80 ∨ ¬ v 73 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 79 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u8x8 (d12652 v h) b80 (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)

theorem d20457 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 79 ∨ v 77 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u7x7 (d15951 v h) (neg2 b58) (neg2 b20) b77 (neg2 b2) (neg2 b18) b79 b80

theorem d20459 (v : Nat → Prop) (h : Inputs v) : v 111 ∨ v 107 ∨ v 106 ∨ v 110 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : ¬ v 111 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u6x6 (d16156 v h) b107 (neg2 b2) b111 b110 b106 (neg2 b18)

theorem d20461 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 29 ∨ v 204 ∨ ¬ v 158 ∨ v 26 ∨ v 132 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u8x8 (d15122 v h) b132 b29 (neg2 b21) b204 (neg2 b18) b26 b168 (neg2 b158)

theorem d20464 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 20 ∨ ¬ v 2 ∨ v 79 ∨ v 77 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u7x7 (d15952 v h) (neg2 b50) (neg2 b20) b77 (neg2 b2) (neg2 b18) b79 b80

theorem d20465 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u6x6 (d15001 v h) (neg2 b18) (neg2 b20) (neg2 b78) (neg2 b7) (neg2 b25) (neg2 b17)

theorem d20468 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 89 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u4x4 (d16142 v h) (neg2 b89) (neg2 b101) (neg2 b18) (neg2 b17)

theorem d20472 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 45 ∨ v 72 ∨ ¬ v 41 ∨ ¬ v 77 ∨ v 31 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u1x0 (d20376 v h) 
  exact u9x9 (d14975 v h) (neg2 b18) b72 b45 b31 b47 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)

theorem d20482 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ ¬ v 29 ∨ v 80 ∨ v 75 ∨ v 79 ∨ ¬ v 26 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b115 : ¬ v 115 := u8x2 (d18998 v h) b41 b79 b80 b157 (neg2 b158) b77 b101
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b46 : v 46 := u5x2 h.g17.c2162 b41 b45 (neg2 b87) b68
  have b66 : v 66 := u5x2 h.g17.c2144 b41 b45 (neg2 b87) b68
  have b22 : ¬ v 22 := u3x1 (d20378 v h) (neg2 b42) (neg2 b46)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b20 : v 20 := u5x0 h.g13.c1482 (neg2 b73) b22 b79 (neg2 b76)
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d20483 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 126 ∨ v 198 ∨ v 19 ∨ v 43 ∨ ¬ v 73 ∨ v 124 ∨ v 196 ∨ v 266 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20484 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 46 ∨ v 71 ∨ ¬ v 45 ∨ ¬ v 157 ∨ v 189 ∨ ¬ v 29 ∨ v 80 ∨ ¬ v 8 ∨ v 79 ∨ ¬ v 26 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u6x1 (d19605 v h) (neg2 b29) (neg2 b26) (neg2 b2) b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b38 : v 38 := u11x0 (d18915 v h) (neg2 b157) (neg2 b8) b71 b79 b80 b34 (neg2 b2) b189 b3 b77
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d20485 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 42 ∨ v 43 ∨ ¬ v 29 ∨ v 80 ∨ v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b45 : v 45 := u5x1 h.g18.c2304 b43 b74 b75 (neg2 b88)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b2 : ¬ v 2 := u13x0 (d20484 v h) (neg2 b46) b71 (neg2 b45) (neg2 b157) b189 (neg2 b29) b80 (neg2 b8) b79 (neg2 b26) b3 b77
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b33 : v 33 := u8x4 (d12581 v h) b68 (neg2 b34) (neg2 b26) (neg2 b78) b67 b66 b25
  exact u3x3 (d20385 v h) (neg2 b17) (neg2 b34) (neg2 b33)

theorem d20486 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 87 ∨ v 43 ∨ ¬ v 73 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  exact u9x9 (d20483 v h) (neg2 b87) b126 b198 b19 b43 (neg2 b73) b124 b196 b266

theorem d20487 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 29 ∨ v 80 ∨ v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b42 : ¬ v 42 := u12x0 (d20482 v h) b43 (neg2 b29) b80 b75 b79 (neg2 b26) b41 b3 b74 (neg2 b76) b77
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b87 : v 87 := u12x0 (d20485 v h) b42 b43 (neg2 b29) b80 b75 b79 (neg2 b78) b41 b3 b74 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b19 : v 19 := u8x0 (d20486 v h) (neg2 b87) b43 (neg2 b73) b124 b196 b266 (neg2 b76)
  have b2 : ¬ v 2 := u3x2 (d20417 v h) (neg2 b19) (neg2 b5)
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b37 : ¬ v 37 := u12x1 (d19344 v h) b77 b2 (neg2 b34) b157 b72 b68 b80 b79 b41 b3 b101
  have b33 : v 33 := u12x0 (d19329 v h) b2 b37 b157 b68 (neg2 b84) (neg2 b29) b189 b154 (neg2 b26) b3 (neg2 b70)
  exact u3x3 (d20385 v h) (neg2 b17) (neg2 b34) (neg2 b33)

theorem d20488 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 66 ∨ v 45 ∨ v 80 ∨ v 79 ∨ v 41 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b87 : ¬ v 87 := u5x3 h.g17.c2144 b41 b45 b66 b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u8x8 (d18945 v h) b156 b80 b79 b154 b157 (neg2 b158) b77 b101

theorem d20489 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 80 ∨ ¬ v 5 ∨ v 79 ∨ ¬ v 26 ∨ v 41 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u8x0 (d20488 v h) b66 b45 b80 b79 b41 b3 b77
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b157 : v 157 := u8x4 (d18998 v h) b41 b79 (neg2 b115) b80 (neg2 b158) b77 b101
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d20490 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 80 ∨ v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b42 : ¬ v 42 := u10x0 (d20489 v h) (neg2 b43) (neg2 b29) b80 (neg2 b5) b79 (neg2 b26) b41 b3 b77
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20491 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 35 ∨ ¬ v 7 ∨ v 166 ∨ v 71 ∨ v 165 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 41 ∨ v 3 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b168 : ¬ v 168 := u6x2 (d17180 v h) b20 (neg2 b73) b167 b165 b166
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d20492 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 27 ∨ v 80 ∨ v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b43 : v 43 := u14x0 (d20487 v h) (neg2 b29) b80 b75 b79 (neg2 b78) b41 b124 b196 b266 b3 b74 (neg2 b76) b25
  have b42 : ¬ v 42 := u10x0 (d20489 v h) (neg2 b43) (neg2 b29) b80 (neg2 b5) b79 (neg2 b26) b41 b3 b77
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b116 : ¬ v 116 := u12x0 (d20490 v h) (neg2 b43) (neg2 b29) b80 b75 b79 (neg2 b78) b41 b3 b74 (neg2 b76) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b2 : ¬ v 2 := u14x0 (d20491 v h) b35 (neg2 b7) b166 b71 b165 (neg2 b43) b27 (neg2 b8) (neg2 b5) (neg2 b73) b41 b3 (neg2 b76)
  have b72 : v 72 := u7x5 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b69
  have b4 : v 4 := u5x4 (d16370 v h) b11 b2 b41 b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d20493 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 43 ∨ v 29 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 158 ∨ v 101 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b2 : v 2 := u3x2 h.g25.c3475 (neg2 b156) (neg2 b67)
  have b19 : v 19 := u8x0 (d20486 v h) (neg2 b87) b43 (neg2 b73) b124 b196 b266 (neg2 b76)
  exact u3x3 (d20417 v h) (neg2 b19) (neg2 b5) (neg2 b2)

theorem d20494 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 32 ∨ v 29 ∨ v 80 ∨ ¬ v 8 ∨ ¬ v 73 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b157 : v 157 := u8x4 (d18998 v h) b41 b79 (neg2 b115) b80 (neg2 b158) b77 b101
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b2 : v 2 := u3x2 h.g25.c3483 (neg2 b157) (neg2 b68)
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d20495 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 80 ∨ v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : ¬ v 29 := u14x0 (d20492 v h) b27 b80 b75 b79 (neg2 b78) b41 b124 b196 b266 b3 b74 (neg2 b76) b25
  have b32 : v 32 := u5x4 h.g15.c1745 b27 b29 (neg2 b78) b75
  have b115 : ¬ v 115 := u12x0 (d20494 v h) (neg2 b32) b29 b80 (neg2 b8) (neg2 b73) b79 (neg2 b78) b41 b3 (neg2 b76) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b2 : v 2 := u3x2 h.g25.c3475 (neg2 b156) (neg2 b67)
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  exact u9x9 (d18995 v h) (neg2 b32) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25

theorem d20497 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 2 ∨ v 41 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d20498 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 41 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b189 : ¬ v 189 := u4x0 (d20497 v h) b2 b41 b3
  have b34 : ¬ v 34 := u7x1 (d18887 v h) (neg2 b27) (neg2 b26) b189 (neg2 b5) b153 b25
  exact u4x4 (d19495 v h) b34 b2 (neg2 b158) b189

theorem d20499 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 2 ∨ v 43 ∨ v 87 ∨ ¬ v 29 ∨ v 75 ∨ v 111 ∨ ¬ v 26 ∨ v 85 ∨ v 3 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u9x9 (d19385 v h) b107 (neg2 b42) (neg2 b86) (neg2 b4) (neg2 b2) b111 (neg2 b26) (neg2 b70) b106

theorem d20500 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 43 ∨ v 87 ∨ ¬ v 29 ∨ ¬ v 80 ∨ v 75 ∨ v 111 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b42 : ¬ v 42 := u11x0 (d20499 v h) (neg2 b2) b43 b87 (neg2 b29) b75 b111 (neg2 b26) b85 b3 b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d20501 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 156 ∨ v 71 ∨ v 67 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 41 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b189 : ¬ v 189 := u4x0 (d20497 v h) b2 b41 b3
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : v 33 := u7x2 (d18960 v h) b67 (neg2 b34) (neg2 b26) b68 b66 b25
  exact u3x3 (d20385 v h) (neg2 b17) (neg2 b34) (neg2 b33)

theorem d20502 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : ¬ v 27 := u6x0 (d20498 v h) (neg2 b5) (neg2 b26) b41 b3 b25
  have b80 : v 80 := u13x1 (d20495 v h) b27 b75 b79 (neg2 b78) b41 b124 b196 b266 b3 b74 (neg2 b76) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b2 : v 2 := u9x0 (d20501 v h) b156 b71 b67 (neg2 b17) (neg2 b26) b41 b3 b25
  have b43 : v 43 := u12x1 (d20500 v h) (neg2 b2) b87 (neg2 b29) (neg2 b80) b75 b111 (neg2 b78) b41 b3 b74 (neg2 b76)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d20503 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 27 ∨ v 201 ∨ v 237 ∨ v 189 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 8 ∨ ¬ v 75 ∨ ¬ v 26 ∨ v 41 ∨ v 153 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b73 : v 73 := u5x1 h.g14.c1688 b27 b74 b31 b32
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20504 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 43 ∨ ¬ v 8 ∨ ¬ v 75 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b27 : ¬ v 27 := u9x2 (d18733 v h) (neg2 b26) b6 b189 b43 b266 b153 b25 b106
  have b2 : ¬ v 2 := u15x0 (d20503 v h) b27 b201 b237 b189 (neg2 b10) (neg2 b29) (neg2 b8) (neg2 b75) (neg2 b26) b41 b153 b74 (neg2 b76) b25
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b20 : ¬ v 20 := u3x1 (d20414 v h) (neg2 b36) (neg2 b34)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20505 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 29 ∨ v 43 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 158 ∨ v 101 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b73 : ¬ v 73 := u16x5 (d20493 v h) (neg2 b116) b43 b29 b80 (neg2 b5) b79 (neg2 b78) b41 b124 b196 b266 (neg2 b158) b101 (neg2 b76) b25
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  exact u3x3 h.g22.c3148 (neg2 b107) (neg2 b87) b43

theorem d20506 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 255 ∨ v 219 ∨ ¬ v 47 ∨ ¬ v 157 ∨ v 87 ∨ v 71 ∨ v 67 ∨ v 29 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b34 : ¬ v 34 := u4x2 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b40)
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b38 : v 38 := u11x0 (d18915 v h) (neg2 b157) (neg2 b8) b71 b79 b80 b34 (neg2 b2) b189 b3 b77
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b9 : ¬ v 9 := u4x0 h.g1.c136 (neg2 b13) (neg2 b45) (neg2 b47)
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d20507 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u11x0 (d20502 v h) b79 (neg2 b78) b41 b124 b196 b266 b3 b74 (neg2 b76) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b29 : ¬ v 29 := u11x0 (d20504 v h) b43 (neg2 b8) (neg2 b75) (neg2 b78) b41 b3 b74 (neg2 b76) b6 b25
  have b116 : ¬ v 116 := u15x0 (d20505 v h) b29 b43 b80 b79 (neg2 b78) b41 b124 b196 b266 (neg2 b158) b101 b106 (neg2 b76) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b157 : v 157 := u8x4 (d18998 v h) b41 b79 (neg2 b115) b80 (neg2 b158) b77 b101
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b24 : ¬ v 24 := u3x0 (d20404 v h) (neg2 b32) (neg2 b26)
  have b73 : ¬ v 73 := u12x5 (d20494 v h) (neg2 b115) (neg2 b32) b29 b80 (neg2 b8) b79 (neg2 b78) b41 b3 (neg2 b76) b25
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b2 : ¬ v 2 := u15x0 (d20506 v h) b255 b219 (neg2 b47) (neg2 b157) b87 b71 b67 b29 b80 b79 (neg2 b78) b41 b3 b25
  exact u9x9 (d20501 v h) b2 b156 b71 b67 (neg2 b17) (neg2 b26) b41 b3 b25

theorem d20508 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 201 ∨ v 237 ∨ v 189 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 8 ∨ ¬ v 75 ∨ ¬ v 26 ∨ v 41 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 153 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u15x1 (d20503 v h) (neg2 b2) b201 b237 b189 (neg2 b10) (neg2 b29) (neg2 b8) (neg2 b75) (neg2 b26) b41 b153 b74 (neg2 b76) b25
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d20509 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 8 ∨ ¬ v 75 ∨ ¬ v 78 ∨ v 41 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b2 : ¬ v 2 := u17x0 (d20508 v h) b201 b237 b189 (neg2 b10) (neg2 b29) (neg2 b8) (neg2 b75) (neg2 b26) b41 b160 b124 b196 b153 b74 (neg2 b76) b25
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b20 : ¬ v 20 := u3x1 (d20414 v h) (neg2 b36) (neg2 b34)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20510 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 2 ∨ v 29 ∨ ¬ v 43 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b66 : ¬ v 66 := u4x2 (d19018 v h) b13 b23 (neg2 b76)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b45 : v 45 := u8x2 (d20488 v h) (neg2 b116) b66 b80 b79 b41 b3 b77
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d20511 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 29 ∨ ¬ v 43 ∨ v 80 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  have b116 : ¬ v 116 := u12x0 (d20510 v h) (neg2 b2) b29 (neg2 b43) b80 b79 (neg2 b78) b41 b3 b106 (neg2 b76) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b157 : v 157 := u8x4 (d18998 v h) b41 b79 (neg2 b115) b80 (neg2 b158) b77 b101
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b24 : ¬ v 24 := u3x0 (d20404 v h) (neg2 b32) (neg2 b26)
  have b73 : ¬ v 73 := u12x5 (d20494 v h) (neg2 b115) (neg2 b32) b29 b80 (neg2 b8) b79 (neg2 b78) b41 b3 (neg2 b76) b25
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b47 : ¬ v 47 := u15x3 (d20506 v h) (neg2 b2) b255 b219 (neg2 b157) b87 b71 b67 b29 b80 b79 (neg2 b78) b41 b3 b25
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b34 : ¬ v 34 := u4x2 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b40)
  have b45 : v 45 := u5x1 h.g17.c2148 b41 b66 b47 (neg2 b88)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  have b38 : v 38 := u11x0 (d18915 v h) (neg2 b157) (neg2 b8) b71 b79 b80 b34 (neg2 b2) b189 b3 b77
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  exact u5x5 h.g17.c2188 b42 b69 b46 b71 b48

theorem d20512 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ v 41 ∨ v 3 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b189 : ¬ v 189 := u4x0 (d20497 v h) b2 b41 b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  exact u11x11 (d18961 v h) (neg2 b34) b188 b33 (neg2 b26) b80 b68 b2 b157 b3 b25 b101

theorem d20513 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u11x0 (d20502 v h) b79 (neg2 b78) b41 b124 b196 b266 b3 b74 (neg2 b76) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b43 : v 43 := u10x0 (d20507 v h) b80 b79 (neg2 b78) b41 b3 b74 (neg2 b76) b6 b25
  have b29 : ¬ v 29 := u12x0 (d20509 v h) (neg2 b8) (neg2 b75) (neg2 b78) b41 b160 b124 b196 b3 b74 (neg2 b76) b25
  have b2 : ¬ v 2 := u12x0 (d20511 v h) b29 (neg2 b43) b80 (neg2 b75) b79 (neg2 b78) b41 b3 b106 (neg2 b76) b25
  have b116 : ¬ v 116 := u8x0 (d20512 v h) b2 b80 (neg2 b26) b41 b3 (neg2 b76) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b156 : v 156 := u9x1 (d20501 v h) b2 b71 b67 (neg2 b17) (neg2 b26) b41 b3 b25
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d20514 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : v 75 := u11x0 (d20502 v h) b79 (neg2 b78) b41 b124 b196 b266 b3 b74 (neg2 b76) b25
  have b80 : v 80 := u9x0 (d20513 v h) b79 (neg2 b78) b41 b3 b74 (neg2 b76) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b8 : ¬ v 8 := u12x1 (d20509 v h) (neg2 b29) (neg2 b75) (neg2 b78) b41 b160 b124 b196 b3 b74 (neg2 b76) b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b2 : v 2 := u9x0 (d20501 v h) b156 b71 b67 (neg2 b17) (neg2 b26) b41 b3 b25
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b29)
  have b20 : v 20 := u3x2 h.g22.c3187 (neg2 b112) (neg2 b76)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b27 : ¬ v 27 := u8x6 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b73 : v 73 := u5x1 h.g14.c1688 b27 b74 b31 b32
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  exact u10x10 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124

theorem d20515 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 41 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b2 : v 2 := u8x1 (d20512 v h) (neg2 b116) b80 (neg2 b26) b41 b3 (neg2 b76) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u6x0 (d20498 v h) (neg2 b5) (neg2 b26) b41 b3 b25
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  exact u10x10 (d20006 v h) (neg2 b76) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85

theorem d20516 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b79 : v 79 := u8x0 (d20514 v h) (neg2 b78) b41 b3 b74 (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b2 : v 2 := u8x1 (d20512 v h) (neg2 b116) b80 (neg2 b26) b41 b3 (neg2 b76) b25
  have b107 : v 107 := u11x0 (d20515 v h) (neg2 b79) (neg2 b26) b41 b160 b124 b196 b3 b106 (neg2 b76) b25
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d20517 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 71 ∨ ¬ v 20 ∨ v 79 ∨ v 78 ∨ v 41 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u9x0 (d20501 v h) b156 b71 b67 (neg2 b17) (neg2 b26) b41 b3 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b157 : v 157 := u10x6 (d19031 v h) b41 b156 b79 b67 b78 (neg2 b2) b3 b77 b101
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b44 : v 44 := u3x2 h.g23.c3189 (neg2 b112) (neg2 b88)
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b46 : v 46 := u5x2 h.g17.c2187 b42 b69 b71 (neg2 b88)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b4 : ¬ v 4 := u8x2 (d19386 v h) (neg2 b10) b77 (neg2 b2) b189 b79 b153 (neg2 b70)
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d20518 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 78 ∨ v 41 ∨ v 3 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b26 : ¬ v 26 := u8x0 (d20517 v h) b71 (neg2 b20) b79 b78 b41 b3 b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b68 : v 68 := u7x1 (d19020 v h) b41 b156 b67 b157 b3 b101
  have b2 : ¬ v 2 := u10x5 (d19031 v h) b41 b156 b79 b67 b78 b157 b3 b77 b101
  exact u6x6 (d18890 v h) (neg2 b68) b156 b71 b2 b3 (neg2 b70)

theorem d20519 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 79 ∨ v 41 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b107 : v 107 := u11x0 (d20515 v h) (neg2 b79) (neg2 b26) b41 b160 b124 b196 b3 b106 (neg2 b76) b25
  have b2 : v 2 := u8x1 (d20512 v h) (neg2 b116) b80 (neg2 b26) b41 b3 (neg2 b76) b25
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d20520 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b78 : ¬ v 78 := u7x0 (d20516 v h) b41 b3 b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : v 79 := u7x0 (d20518 v h) b78 b41 b3 (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u10x0 (d20519 v h) (neg2 b79) b41 b160 b124 b196 b3 b106 (neg2 b76) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b2 : ¬ v 2 := u10x5 (d19017 v h) b154 b156 (neg2 b7) b80 b78 b157 (neg2 b158) b77 b101
  have b189 : ¬ v 189 := u4x0 (d20497 v h) b2 b41 b3
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  exact u9x9 (d19403 v h) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b41 b3 b101

theorem d20521 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 157 ∨ v 189 ∨ v 107 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b87 : ¬ v 87 := u8x1 (d20486 v h) b19 b43 (neg2 b73) b124 b196 b266 (neg2 b76)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u9x9 (d19365 v h) b157 b156 (neg2 b2) b189 b80 b79 b154 b3 b101

theorem d20522 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b20 : v 20 := u5x0 h.g13.c1482 (neg2 b73) b22 b79 (neg2 b76)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d20523 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b46 : ¬ v 46 := u9x0 (d20522 v h) (neg2 b43) (neg2 b5) (neg2 b73) (neg2 b2) b80 b79 (neg2 b41) (neg2 b76)
  have b22 : v 22 := u7x2 (d14936 v h) b79 b46 (neg2 b41) b80 b77 (neg2 b17)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d20524 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 157 ∨ v 75 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b37 : v 37 := u6x2 (d19253 v h) b75 (neg2 b84) (neg2 b34) (neg2 b2) b74
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d20525 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 87 ∨ v 75 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u9x0 (d20523 v h) (neg2 b5) (neg2 b73) (neg2 b2) b80 b79 (neg2 b41) (neg2 b76) b77
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : v 157 := u8x4 (d18945 v h) b156 b80 b79 b154 (neg2 b158) b77 b101
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b45 : v 45 := u5x1 h.g18.c2304 b43 b74 b75 (neg2 b88)
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b84 : ¬ v 84 := u7x0 (d20524 v h) (neg2 b29) (neg2 b157) b75 (neg2 b2) (neg2 b26) b74
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b189 : v 189 := u13x5 (d20484 v h) (neg2 b2) (neg2 b46) b71 (neg2 b45) (neg2 b157) (neg2 b29) b80 (neg2 b8) b79 (neg2 b26) b3 b77
  have b20 : v 20 := u5x0 h.g13.c1482 (neg2 b73) b22 b79 (neg2 b76)
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g26.c3488 (neg2 b157) (neg2 b92) b50

theorem d20526 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b43 : ¬ v 43 := u9x0 (d20523 v h) (neg2 b5) (neg2 b73) (neg2 b2) b80 b79 (neg2 b41) (neg2 b76) b77
  have b87 : ¬ v 87 := u8x1 (d20486 v h) b19 b43 (neg2 b73) b124 b196 b266 (neg2 b76)
  have b29 : ¬ v 29 := u12x0 (d20525 v h) b87 b75 (neg2 b2) b80 b79 (neg2 b26) (neg2 b41) b3 b74 (neg2 b76) b77
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  have b32 : v 32 := u5x4 h.g15.c1745 b27 b29 (neg2 b78) b75
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b68 : v 68 := u5x4 h.g14.c1587 b25 b29 (neg2 b78) b31
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d20527 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 22 ∨ v 20 ∨ ¬ v 7 ∨ v 214 ∨ v 250 ∨ v 178 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : v 44 := u7x3 (d15106 v h) b79 b80 b77 b20 (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c133 (neg2 b7) (neg2 b44) (neg2 b47)
  exact u6x6 (d15274 v h) (neg2 b76) b250 b214 b178 b23 b13

theorem d20528 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b22 : v 22 := u5x2 h.g13.c1508 b20 b21 b79 b80
  have b116 : ¬ v 116 := u13x0 (d20527 v h) (neg2 b22) b20 (neg2 b7) b214 b250 b178 b80 b79 (neg2 b41) b3 (neg2 b76) b77
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b73 : v 73 := u5x1 h.g15.c1706 b27 b30 b31 b32
  have b132 : ¬ v 132 := u6x5 (d17125 v h) b20 (neg2 b73) b131 b130 b129
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d20529 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 266 ∨ v 3 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b189 : v 189 := u11x0 (d20528 v h) (neg2 b29) (neg2 b75) (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b3 (neg2 b76) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b94 : v 94 := u4x0 (d17288 v h) (neg2 b244) b243 b242
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b20 : v 20 := u5x0 h.g13.c1458 b77 b22 (neg2 b75) (neg2 b76)
  exact u3x3 (d20415 v h) (neg2 b58) (neg2 b20) (neg2 b60)

theorem d20530 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 189 ∨ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 124 ∨ v 266 ∨ ¬ v 158 ∨ v 101 ∨ v 153 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b180 : ¬ v 180 := u4x1 (d17201 v h) b13 b178 b179
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b256 : ¬ v 256 := u6x0 (d17023 v h) b24 b337 b338 b339 (neg2 b75)
  exact u4x4 (d17083 v h) b256 (neg2 b84) b374 b373

theorem d20531 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 23 ∨ v 214 ∨ v 250 ∨ v 142 ∨ v 178 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d20533 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 115 ∨ v 3 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b199 : ¬ v 199 := u7x4 (d18845 v h) b6 (neg2 b115) b198 (neg2 b17) b5 (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20535 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : v 75 := u13x0 (d20526 v h) (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b124 b196 b266 b3 b74 (neg2 b76) b25
  have b29 : ¬ v 29 := u11x0 (d20529 v h) (neg2 b75) (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b266 b3 (neg2 b76) b25
  have b189 : ¬ v 189 := u9x6 (d18787 v h) b29 (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 b261 b25
  have b116 : ¬ v 116 := u17x0 (d20530 v h) b189 b29 (neg2 b75) (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b124 b266 (neg2 b158) b101 b153 b106 (neg2 b76) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b24 : ¬ v 24 := u3x0 (d20404 v h) (neg2 b32) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b34 : ¬ v 34 := u4x2 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b40)
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b5 : v 5 := u6x0 (d20533 v h) (neg2 b68) (neg2 b17) (neg2 b115) b3 b6
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b252 : ¬ v 252 := u6x0 (d17070 v h) b23 b367 b365 (neg2 b76) b366
  exact u4x4 (d17034 v h) b252 (neg2 b83) b346 b345

theorem d20536 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 37 ∨ ¬ v 34 ∨ v 178 ∨ v 33 ∨ v 75 ∨ v 66 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d20537 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 29 ∨ v 33 ∨ v 75 ∨ v 2 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b84 : ¬ v 84 := u11x0 (d20536 v h) b37 (neg2 b34) b178 b33 b75 b66 (neg2 b26) (neg2 b78) b74 (neg2 b76)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u12x0 (d18946 v h) (neg2 b11) (neg2 b34) (neg2 b8) b80 b33 (neg2 b5) (neg2 b26) (neg2 b115) b66 b3 b25
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d20538 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 33 ∨ v 75 ∨ v 2 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u13x0 (d20537 v h) (neg2 b29) b33 b75 b2 (neg2 b8) b80 (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b194 : ¬ v 194 := u4x1 (d16812 v h) b2 b34 b153
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b127 : v 127 := u5x1 h.g40.c5267 b21 b163 b53 (neg2 b244)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b71 : v 71 := u7x0 (d15736 v h) b2 (neg2 b5) b42 (neg2 b43) b72 b69
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  exact u6x6 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125 b126

theorem d20539 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 189 ∨ ¬ v 26 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b13 : ¬ v 13 := u4x0 h.g1.c84 (neg2 b15) (neg2 b31) (neg2 b32)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d20540 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 29 ∨ v 178 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 75 ∨ v 2 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 78 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b32 : v 32 := u5x4 h.g15.c1745 b27 b29 (neg2 b78) b75
  have b31 : ¬ v 31 := u6x0 (d20539 v h) (neg2 b32) (neg2 b34) b189 (neg2 b26) b153
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b68 : v 68 := u5x4 h.g14.c1587 b25 b29 (neg2 b78) b31
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b23 : v 23 := u7x1 (d20531 v h) (neg2 b73) b214 b250 b142 b178 (neg2 b76)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b156 : v 156 := u8x0 (d18956 v h) (neg2 b26) (neg2 b115) b2 b157 b3 b25 (neg2 b70)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u9x4 (d20483 v h) (neg2 b87) b126 b198 b19 (neg2 b73) b124 b196 b266
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  exact u12x12 (d18946 v h) (neg2 b43) (neg2 b11) (neg2 b34) (neg2 b8) b80 b33 (neg2 b5) (neg2 b26) (neg2 b115) b66 b3 b25

theorem d20541 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u9x0 (d20535 v h) b80 b79 (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b29 : ¬ v 29 := u12x0 (d20538 v h) b33 b75 b2 (neg2 b8) b80 (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b189 : v 189 := u17x0 (d20540 v h) b29 b178 b33 (neg2 b5) (neg2 b73) b75 b2 (neg2 b8) b80 (neg2 b78) b124 b196 b266 b3 (neg2 b76) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u8x8 (d18777 v h) b29 (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25

theorem d20542 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 201 ∨ v 237 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 75 ∨ v 2 ∨ ¬ v 8 ∨ v 80 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 158 ∨ v 153 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b17 : v 17 := u5x0 h.g12.c1332 b21 b66 (neg2 b75) (neg2 b76)
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b20 : ¬ v 20 := u3x1 (d20414 v h) (neg2 b36) (neg2 b34)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b22 : v 22 := u5x2 h.g13.c1508 b20 b21 b79 b80
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b38 : ¬ v 38 := u3x0 (d20399 v h) (neg2 b22) (neg2 b34)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g42.c5738 b30 b38 b46 b204 b240

theorem d20543 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 75 ∨ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b17 : v 17 := u5x0 h.g12.c1332 b21 b66 (neg2 b75) (neg2 b76)
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b189 : v 189 := u15x0 (d20542 v h) b201 b237 (neg2 b10) (neg2 b29) (neg2 b75) b2 (neg2 b8) b80 b79 (neg2 b26) (neg2 b41) (neg2 b158) b153 (neg2 b76)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b94 : v 94 := u4x0 (d17288 v h) (neg2 b244) b243 b242
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b20 : ¬ v 20 := u3x1 (d20415 v h) (neg2 b58) (neg2 b60)
  have b168 : v 168 := u4x0 (d8025 v h) b25 (neg2 b189) b57
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b22 : v 22 := u5x2 h.g13.c1508 b20 b21 b79 b80
  have b73 : ¬ v 73 := u6x1 (d17180 v h) b20 (neg2 b168) b167 b165 b166
  have b85 : v 85 := u5x0 (d17176 v h) (neg2 b168) b167 b165 b166
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  exact u5x5 h.g17.c2213 b42 (neg2 b85) b46 b71 b72

theorem d20544 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 29 ∨ ¬ v 75 ∨ ¬ v 78 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b172 : ¬ v 172 := u5x3 (d17191 v h) b29 (neg2 b78) b171 b170
  have b208 : ¬ v 208 := u5x2 (d17247 v h) b29 (neg2 b78) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17295 v h) b29 (neg2 b78) b243 b242
  have b136 : ¬ v 136 := u5x2 (d17135 v h) b29 (neg2 b78) b135 b134
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d20545 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 81 ∨ v 45 ∨ ¬ v 17 ∨ ¬ v 9 ∨ v 37 ∨ ¬ v 21 ∨ v 29 ∨ ¬ v 75 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 158 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b61 : v 61 := u5x4 h.g41.c5421 b29 b37 b45 b53
  have b58 : ¬ v 58 := u3x0 (d20406 v h) (neg2 b61) (neg2 b21)
  have b57 : ¬ v 57 := u4x2 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d20546 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 34 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  exact u3x3 (d20431 v h) (neg2 b34) (neg2 b19) b5

theorem d20547 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 9 ∨ v 37 ∨ ¬ v 21 ∨ v 29 ∨ ¬ v 75 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 158 ∨ ¬ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  exact u14x14 (d20545 v h) (neg2 b5) b81 b45 (neg2 b17) (neg2 b9) b37 (neg2 b21) b29 (neg2 b75) b124 b196 b266 (neg2 b158) (neg2 b76)

theorem d20548 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 75 ∨ v 3 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u3x3 (d17105 v h) b3 b116 b115

theorem d20549 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 29 ∨ ¬ v 75 ∨ v 2 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 158 ∨ v 153 ∨ v 106 ∨ ¬ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : ¬ v 9 := u16x2 (d20547 v h) (neg2 b17) (neg2 b5) b37 (neg2 b21) b29 (neg2 b75) b80 b79 (neg2 b41) b124 b196 b266 (neg2 b158) (neg2 b76) b77
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d20550 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b2 : ¬ v 2 := u9x0 (d20535 v h) b80 b79 (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b75 : v 75 := u9x0 (d20541 v h) b80 b79 (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b29 : ¬ v 29 := u11x0 (d20543 v h) (neg2 b75) b2 b80 b79 (neg2 b78) (neg2 b41) b3 (neg2 b76) b6 b25
  have b21 : v 21 := u5x0 (d20544 v h) b29 (neg2 b75) (neg2 b78) (neg2 b76)
  have b17 : v 17 := u4x0 (d20548 v h) (neg2 b75) b3 (neg2 b76)
  have b189 : v 189 := u18x0 (d20549 v h) (neg2 b17) (neg2 b21) b29 (neg2 b75) b2 b80 b79 (neg2 b41) b160 b124 b196 b266 (neg2 b158) b153 b106 (neg2 b76) b77
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u8x8 (d18777 v h) b29 (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25

theorem d20551 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 178 ∨ ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b23 : v 23 := u7x1 (d20531 v h) (neg2 b73) b214 b250 b142 b178 (neg2 b76)
  exact u3x3 (d20389 v h) (neg2 b23) (neg2 b13) (neg2 b2)

theorem d20552 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 101 ∨ v 153 ∨ v 261 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b31 : v 31 := u7x0 (d20551 v h) b178 (neg2 b73) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b76)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b189 : v 189 := u6x2 (d18973 v h) (neg2 b31) (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b252 : v 252 := u4x0 (d17048 v h) (neg2 b91) b351 b352
  have b250 : v 250 := u5x4 (d17308 v h) b23 (neg2 b73) (neg2 b252) b251
  have b274 : v 274 := u4x0 (d16912 v h) b275 (neg2 b252) b13
  have b14 : v 14 := u3x2 h.g32.c4081 (neg2 b250) (neg2 b70)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : ¬ v 10 := u4x0 h.g3.c248 (neg2 b14) (neg2 b29) (neg2 b31)
  exact u3x3 (d12729 v h) (neg2 b172) b10 b261

theorem d20553 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 73 ∨ ¬ v 2 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 26 ∨ v 153 ∨ v 74 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  exact u11x11 (d18974 v h) b73 b31 b189 b67 (neg2 b83) (neg2 b80) (neg2 b26) (neg2 b2) b153 b25 b74

theorem d20554 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u10x0 (d20552 v h) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b41) b101 b153 b261 (neg2 b76) b25
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b189 : v 189 := u11x0 (d20553 v h) b73 (neg2 b2) b67 (neg2 b83) (neg2 b29) (neg2 b80) (neg2 b26) b153 b74 b25
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d20555 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 42 ∨ ¬ v 17 ∨ v 2 ∨ v 71 ∨ ¬ v 83 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b72 : v 72 := u7x5 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b69
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20556 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b2 : ¬ v 2 := u8x0 (d20554 v h) (neg2 b80) (neg2 b78) (neg2 b41) b3 b74 (neg2 b76) b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : v 17 := u5x0 h.g12.c1329 b21 b66 b67 (neg2 b76)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b189 : v 189 := u12x0 (d20555 v h) b42 (neg2 b17) b2 b71 (neg2 b83) (neg2 b29) (neg2 b26) b3 b106 (neg2 b76) b6
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20557 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20558 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b107 : v 107 := u9x0 (d20557 v h) (neg2 b2) (neg2 b79) (neg2 b26) b124 b196 b266 b106 (neg2 b76)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d20559 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 2 ∨ v 178 ∨ ¬ v 17 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 78 ∨ v 3 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  exact u7x7 (d20531 v h) (neg2 b73) b23 b214 b250 b142 b178 (neg2 b76)

theorem d20560 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b80 : ¬ v 80 := u7x0 (d20556 v h) (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b79 : v 79 := u8x1 (d20550 v h) b80 (neg2 b78) b3 b74 (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b2 : ¬ v 2 := u9x0 (d20558 v h) (neg2 b79) (neg2 b26) b160 b124 b196 b266 b106 (neg2 b76)
  have b189 : v 189 := u11x0 (d20559 v h) b2 b178 (neg2 b17) (neg2 b84) (neg2 b29) (neg2 b79) (neg2 b78) b3 b106 (neg2 b76)
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20561 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 110 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b19 : v 19 := u9x5 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b27 b110 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  exact u3x3 (d20417 v h) (neg2 b19) (neg2 b5) (neg2 b2)

theorem d20562 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 27 ∨ v 26 ∨ v 42 ∨ ¬ v 17 ∨ ¬ v 79 ∨ v 110 ∨ v 3 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b230 : ¬ v 230 := u6x1 (d17033 v h) b26 (neg2 b79) b341 b342 b343
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b157 : ¬ v 157 := u6x0 (d18714 v h) b34 b110 b26 b3 b25
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b121 : ¬ v 121 := u3x0 h.g23.c3256 (neg2 b92) b50
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g6.c549 (neg2 b27) (neg2 b31) (neg2 b43)
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d20563 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 66 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 17 ∨ v 72 ∨ ¬ v 41 ∨ v 69 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u4x4 (d19018 v h) b13 b23 (neg2 b66) (neg2 b76)

theorem d20564 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 189 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 110 ∨ ¬ v 41 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u9x0 (d20561 v h) (neg2 b2) (neg2 b79) b110 b124 b196 b266 b106 (neg2 b76)
  have b29 : ¬ v 29 := u5x4 (d19322 v h) (neg2 b30) (neg2 b27) b189 b153
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b66 : v 66 := u5x2 (d18827 v h) b29 b110 b3 b25
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b81 : ¬ v 81 := u4x2 (d17359 v h) b106 b107 b35
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b43 : ¬ v 43 := u10x0 (d20563 v h) (neg2 b5) (neg2 b66) (neg2 b27) (neg2 b30) (neg2 b17) b72 (neg2 b41) b69 (neg2 b76)
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b87 : ¬ v 87 := u8x1 (d20486 v h) b19 b43 (neg2 b73) b124 b196 b266 (neg2 b76)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b45 : v 45 := u5x1 h.g18.c2304 b43 b74 b75 (neg2 b88)
  have b34 : v 34 := u6x1 (d18714 v h) (neg2 b157) b110 b26 b3 b25
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b4 : ¬ v 4 := u6x3 (d19315 v h) (neg2 b2) b153 (neg2 b70) b189 (neg2 b34)
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  exact u6x6 (d19679 v h) b12 b46 (neg2 b71) b4 b122 b3

theorem d20565 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 174 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 75 ∨ v 189 ∨ v 153 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b22 : v 22 := u5x0 (d18011 v h) b11 b174 (neg2 b75) (neg2 b76)
  exact u4x4 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d20566 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u6x0 (d20560 v h) b3 b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b26 : ¬ v 26 := u9x2 (d20558 v h) (neg2 b2) (neg2 b79) b160 b124 b196 b266 b106 (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b27 : v 27 := u9x0 (d20561 v h) (neg2 b2) (neg2 b79) b110 b124 b196 b266 b106 (neg2 b76)
  have b189 : ¬ v 189 := u10x0 (d20562 v h) (neg2 b27) b26 b42 (neg2 b17) (neg2 b79) b110 b3 b6 b25
  have b75 : v 75 := u14x0 (d20564 v h) b189 b26 (neg2 b2) (neg2 b79) b110 (neg2 b41) b124 b196 b266 b3 b74 (neg2 b76) b25
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b11 : v 11 := u8x0 (d20565 v h) b174 (neg2 b36) (neg2 b20) (neg2 b75) b189 b153 (neg2 b76)
  have b5 : ¬ v 5 := u4x0 h.g0.c72 (neg2 b11) (neg2 b27) (neg2 b30)
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  exact u4x4 (d9352 v h) (neg2 b19) (neg2 b36) (neg2 b20) b5

theorem d20567 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 189 ∨ ¬ v 29 ∨ v 66 ∨ v 68 ∨ ¬ v 84 ∨ v 112 ∨ v 78 ∨ v 124 ∨ v 196 ∨ v 266 ∨ v 153 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b19 : v 19 := u9x5 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b27 b110 b106
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  exact u5x5 h.g13.c1470 b20 (neg2 b73) b78 b23 (neg2 b76)

theorem d20568 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 2 ∨ v 112 ∨ v 78 ∨ ¬ v 41 ∨ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b26 : ¬ v 26 := u18x0 (d20567 v h) b33 (neg2 b5) (neg2 b34) b189 (neg2 b29) b66 b68 (neg2 b84) b112 b78 b124 b196 b266 b153 b106 (neg2 b76) b25
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b43 : v 43 := u9x4 (d18677 v h) b26 b2 b6 b27 b266 (neg2 b158) b25 b101
  have b19 : v 19 := u9x5 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b27 b110 b106
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d20569 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u6x0 (d20560 v h) b3 b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b2 : ¬ v 2 := u7x0 (d20566 v h) b80 b3 b74 (neg2 b76) b6 b25
  have b189 : v 189 := u10x0 (d20568 v h) b2 b112 b78 (neg2 b41) b3 b106 (neg2 b76) b6 b25
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20570 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 157 ∨ v 81 ∨ ¬ v 48 ∨ v 86 ∨ v 189 ∨ ¬ v 75 ∨ ¬ v 20 ∨ ¬ v 35 ∨ v 79 ∨ ¬ v 83 ∨ v 78 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 266 ∨ ¬ v 158 ∨ v 153 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b5 : v 5 := u7x1 (d17516 v h) b19 b160 b124 b196 b106 (neg2 b76)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b199 : ¬ v 199 := u7x1 (d17907 v h) b19 (neg2 b85) b196 b43 (neg2 b75) (neg2 b76)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20571 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b41 : v 41 := u6x0 (d20520 v h) b3 b74 (neg2 b76) b6 b25
  have b78 : ¬ v 78 := u6x0 (d20560 v h) b3 b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u6x0 (d20569 v h) b3 b74 (neg2 b76) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : v 17 := u4x0 (d20548 v h) (neg2 b75) b3 (neg2 b76)
  have b189 : ¬ v 189 := u8x3 (d19034 v h) b79 (neg2 b41) (neg2 b17) b78 (neg2 b76) b3 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b7 : v 7 := u20x0 (d20570 v h) b157 b81 (neg2 b48) b86 b189 (neg2 b75) (neg2 b20) (neg2 b35) b79 (neg2 b83) b78 b160 b124 b196 b266 (neg2 b158) b153 b106 (neg2 b76)
  have b2 : ¬ v 2 := u3x2 (d20413 v h) (neg2 b7) (neg2 b20)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  exact u4x4 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43) (neg2 b48)

theorem d20572 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 106 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  exact u4x4 (d17356 v h) b106 b107 b6 (neg2 b69)

theorem d20573 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 78 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d20574 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 17 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u7x2 (d19143 v h) b80 b79 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  exact u7x7 (d19095 v h) b79 b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)

theorem d20575 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 78 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b189 : ¬ v 189 := u11x4 (d19266 v h) (neg2 b115) (neg2 b80) b41 (neg2 b29) (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b73 : v 73 := u11x1 (d20553 v h) b189 (neg2 b2) b67 (neg2 b83) (neg2 b29) (neg2 b80) (neg2 b26) b153 b74 b25
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  exact u7x7 (d20551 v h) b31 b178 (neg2 b73) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b76)

theorem d20576 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ v 178 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b73 : v 73 := u11x1 (d20553 v h) b189 (neg2 b2) b67 (neg2 b83) (neg2 b29) (neg2 b80) (neg2 b26) b153 b74 b25
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  exact u7x7 (d20551 v h) b31 b178 (neg2 b73) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b76)

theorem d20577 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 33 ∨ v 189 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u4x4 (d19571 v h) b11 b38 b46 b189

theorem d20578 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 178 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u10x0 (d20576 v h) b189 b178 (neg2 b2) (neg2 b80) (neg2 b26) (neg2 b78) b74 (neg2 b76) b25
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1455 b77 b22 b79 (neg2 b76)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u4x4 (d19563 v h) b7 b36 b44 b189

theorem d20579 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ ¬ v 78 ∨ v 101 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b41 : v 41 := u10x0 (d20575 v h) (neg2 b2) (neg2 b80) (neg2 b26) (neg2 b78) (neg2 b70) (neg2 b3) b74 (neg2 b76) b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b189 : v 189 := u11x0 (d20578 v h) b178 (neg2 b41) (neg2 b2) (neg2 b80) b79 (neg2 b26) (neg2 b78) b74 (neg2 b76) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b37 : ¬ v 37 := u12x0 (d19277 v h) b116 b188 (neg2 b41) (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u13x13 (d19282 v h) (neg2 b76) b9 (neg2 b49) (neg2 b91) b170 b242 b206 b37 (neg2 b41) b275 (neg2 b17) (neg2 b3) (neg2 b70)

theorem d20580 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 2 ∨ ¬ v 115 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 101 ∨ ¬ v 3 ∨ v 74 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b189 : ¬ v 189 := u11x4 (d19266 v h) (neg2 b115) (neg2 b80) b41 (neg2 b29) (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : v 33 := u10x1 (d19190 v h) (neg2 b115) b156 b41 (neg2 b29) (neg2 b34) b2 (neg2 b26) (neg2 b3) b101
  exact u3x3 (d20385 v h) (neg2 b17) (neg2 b34) (neg2 b33)

theorem d20581 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 79 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b3 : v 3 := u5x0 (d20571 v h) b74 (neg2 b76) b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b2 : ¬ v 2 := u8x0 (d20579 v h) b79 (neg2 b78) b101 (neg2 b3) b74 (neg2 b76) b25
  have b41 : v 41 := u11x0 (d20580 v h) b2 (neg2 b115) (neg2 b29) (neg2 b80) (neg2 b17) (neg2 b26) b101 (neg2 b3) b74 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b68 : v 68 := u7x4 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b66 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b156 : v 156 := u7x1 (d19101 v h) (neg2 b158) b154 (neg2 b41) b157 (neg2 b3) b101
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20582 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u5x0 (d20571 v h) b74 (neg2 b76) b6 b25
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b2 : ¬ v 2 := u8x0 (d20579 v h) b79 (neg2 b78) b101 (neg2 b3) b74 (neg2 b76) b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b41 : v 41 := u11x0 (d20580 v h) b2 (neg2 b115) (neg2 b29) (neg2 b80) (neg2 b17) (neg2 b26) b101 (neg2 b3) b74 b25
  have b189 : v 189 := u7x0 (d20581 v h) b79 (neg2 b78) b74 (neg2 b76) b6 b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b37 : ¬ v 37 := u12x0 (d19277 v h) b116 b188 (neg2 b41) (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b53 : v 53 := u5x3 h.g41.c5321 b21 b37 b163 (neg2 b244)
  have b10 : v 10 := u5x0 (d17289 v h) (neg2 b70) (neg2 b244) b243 b242
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49) (neg2 b53)

theorem d20583 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 106 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d20584 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 26 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b266 : v 266 := u9x6 (d20558 v h) (neg2 b2) (neg2 b79) (neg2 b26) b160 b124 b196 b106 (neg2 b76)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : ¬ v 27 := u8x0 (d20583 v h) (neg2 b2) (neg2 b26) b160 b124 b196 b106 (neg2 b76)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  exact u6x6 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b162 b160

theorem d20585 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 67 ∨ v 66 ∨ v 68 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  exact u7x7 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b68 b66 b25

theorem d20586 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 2 ∨ ¬ v 116 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 101 ∨ ¬ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b34 : ¬ v 34 := u7x0 (d20585 v h) b67 b66 b68 (neg2 b17) (neg2 b26) b25
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  exact u15x15 (d19258 v h) b34 b2 b187 b115 (neg2 b79) (neg2 b57) (neg2 b240) b41 (neg2 b29) b343 (neg2 b189) (neg2 b26) (neg2 b3) b341 b101

theorem d20587 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 178 ∨ ¬ v 41 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b2 : ¬ v 2 := u8x0 (d20584 v h) (neg2 b79) (neg2 b76) b160 b124 b196 (neg2 b26) b106
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b75 : v 75 := u11x5 (d20536 v h) (neg2 b84) b37 (neg2 b34) b178 b33 b66 (neg2 b26) (neg2 b78) b74 (neg2 b76)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b9 : v 9 := u9x3 (d19166 v h) b37 (neg2 b84) (neg2 b41) (neg2 b75) b189 (neg2 b17) (neg2 b3) (neg2 b70)
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : ¬ v 73 := u7x0 (d20531 v h) b23 b214 b250 b142 b178 (neg2 b76)
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d20588 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : v 3 := u5x0 (d20571 v h) b74 (neg2 b76) b6 b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b79 : v 79 := u6x0 (d20582 v h) (neg2 b78) b74 (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b2 : ¬ v 2 := u8x0 (d20584 v h) (neg2 b79) (neg2 b76) b160 b124 b196 (neg2 b26) b106
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b41 : v 41 := u10x0 (d20586 v h) b2 (neg2 b116) (neg2 b29) (neg2 b79) (neg2 b17) (neg2 b26) b101 (neg2 b3) b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b189 : v 189 := u16x0 (d20587 v h) b178 (neg2 b41) (neg2 b84) (neg2 b29) (neg2 b79) (neg2 b17) (neg2 b26) (neg2 b78) b160 b124 b196 (neg2 b70) (neg2 b3) b74 (neg2 b76)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d20589 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 79 ∨ v 78 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u7x1 (d19313 v h) b79 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  exact u7x7 (d19171 v h) b78 b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)

theorem d20590 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 20 ∨ v 79 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  exact u4x4 (d7900 v h) b79 b78 b15 b7

theorem d20591 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ v 37 ∨ v 36 ∨ ¬ v 21 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d20592 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u5x0 (d20588 v h) b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u5x0 (d20571 v h) b74 (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u6x0 (d20589 v h) b79 b78 (neg2 b70) (neg2 b3) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  have b2 : ¬ v 2 := u6x0 (d20590 v h) (neg2 b40) (neg2 b34) (neg2 b20) b79 b78
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b153 : v 153 := u6x0 (d20591 v h) b189 b37 b36 (neg2 b21) (neg2 b20)
  have b33 : v 33 := u6x4 (d17566 v h) (neg2 b80) b151 b115 b25 (neg2 b153)
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d20593 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 ∨ v 26 ∨ ¬ v 79 ∨ v 78 ∨ v 101 ∨ ¬ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b80 : v 80 := u7x0 (d19308 v h) b41 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b118 : v 118 := u7x3 (d15391 v h) b4 (neg2 b80) (neg2 b70) (neg2 b79) b26 b154
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u3x3 (d20385 v h) (neg2 b17) (neg2 b34) (neg2 b33)

theorem d20594 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 2 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u5x0 (d20592 v h) b74 (neg2 b76) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u5x0 (d20588 v h) b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u5x0 (d20571 v h) b74 (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b41 : v 41 := u8x0 (d20593 v h) (neg2 b17) b26 (neg2 b79) b78 b101 (neg2 b3) b25
  have b80 : v 80 := u8x1 (d19104 v h) b78 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u6x0 (d19319 v h) (neg2 b79) b116 b188 b25 b101
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u11x1 (d18017 v h) b4 b35 b156 b228 b192 (neg2 b70) b193 b157 b229 b6
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b266 : v 266 := u9x6 (d20561 v h) b27 (neg2 b2) (neg2 b79) b110 b124 b196 b106 (neg2 b76)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d20595 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u5x0 (d20592 v h) b74 (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u5x0 (d20588 v h) b74 (neg2 b76) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u6x0 (d20594 v h) (neg2 b2) b74 (neg2 b76) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b189 : ¬ v 189 := u6x0 (d19319 v h) (neg2 b79) b116 b188 b25 b101
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b45 : v 45 := u4x1 (d19515 v h) b37 b9 b189
  have b44 : v 44 := u4x2 (d19563 v h) b7 b36 b189
  exact u4x4 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d20596 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 ∨ v 266 ∨ v 2 ∨ ¬ v 79 ∨ v 78 ∨ v 124 ∨ v 196 ∨ v 101 ∨ ¬ v 3 ∨ v 106 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u7x0 (d19308 v h) b41 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b26 : v 26 := u8x2 (d20593 v h) b41 (neg2 b17) (neg2 b79) b78 b101 (neg2 b3) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b189 : ¬ v 189 := u6x0 (d19319 v h) (neg2 b79) b116 b188 b25 b101
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b19 : v 19 := u9x5 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b27 b110 b106
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : v 51 := u4x3 (d17354 v h) b106 b107 (neg2 b89)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d20597 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u5x0 (d20595 v h) b74 (neg2 b76) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b79 : v 79 := u5x0 (d20592 v h) b74 (neg2 b76) b6 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b78 : ¬ v 78 := u5x0 (d20588 v h) b74 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : v 3 := u5x0 (d20571 v h) b74 (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b41 : v 41 := u13x0 (d20596 v h) (neg2 b17) b266 b2 (neg2 b79) b78 b124 b196 b101 (neg2 b3) b106 (neg2 b76) b25
  have b80 : v 80 := u8x1 (d19104 v h) b78 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : v 26 := u7x5 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b154
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u6x0 (d19319 v h) (neg2 b79) b116 b188 b25 b101
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b19 : v 19 := u9x5 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b27 b110 b106
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b35 : ¬ v 35 := u3x0 (d20380 v h) (neg2 b34) (neg2 b19)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b230 : v 230 := u5x4 h.g37.c4766 b6 b35 b43 (neg2 b199)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d20598 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b78 : ¬ v 78 := u5x0 (d20588 v h) b74 (neg2 b76) b6 b25
  have b79 : v 79 := u5x0 (d20592 v h) b74 (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b2 : ¬ v 2 := u5x0 (d20595 v h) b74 (neg2 b76) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : ¬ v 17 := u5x0 (d20597 v h) b74 (neg2 b76) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b153 : v 153 := u6x0 (d20591 v h) b189 b37 b36 (neg2 b21) (neg2 b20)
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b33 : v 33 := u5x0 (d17167 v h) (neg2 b82) (neg2 b153) b152 b151
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d20599 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 3 ∨ v 189 ∨ v 41 ∨ ¬ v 2 ∨ v 101 ∨ ¬ v 20 ∨ v 79 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b156 : v 156 := u9x1 (d19365 v h) b157 (neg2 b2) b189 b80 b79 b154 b3 b101
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b49 : ¬ v 49 := u4x0 h.g9.c761 (neg2 b54) (neg2 b57) (neg2 b62)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  exact u4x4 (d9959 v h) b50 (neg2 b230) b49 (neg2 b158)

theorem d20600 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 115 ∨ v 3 ∨ v 41 ∨ ¬ v 2 ∨ v 101 ∨ ¬ v 20 ∨ v 79 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b157 : v 157 := u8x4 (d18998 v h) b41 b79 (neg2 b115) b80 (neg2 b158) b77 b101
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b49 : ¬ v 49 := u4x0 h.g9.c761 (neg2 b54) (neg2 b57) (neg2 b62)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  exact u4x4 (d9959 v h) b50 (neg2 b230) b49 (neg2 b158)

theorem d20601 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 189 ∨ v 41 ∨ v 27 ∨ ¬ v 2 ∨ v 101 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b116 : ¬ v 116 := u9x0 (d20599 v h) b3 b189 b41 (neg2 b2) b101 (neg2 b20) b79 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b80 : v 80 := u9x0 (d20600 v h) (neg2 b115) b3 b41 (neg2 b2) b101 (neg2 b20) b79 b77
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b73 : ¬ v 73 := u7x2 (d20551 v h) b31 b178 (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b76)
  exact u5x5 h.g15.c1705 b27 b73 b30 b31 (neg2 b80)

theorem d20602 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 2 ∨ v 106 ∨ ¬ v 26 ∨ ¬ v 70 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u5x0 (d14912 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b107 : v 107 := u5x1 (d20459 v h) b111 b106 b110 (neg2 b2)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d20603 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 3 ∨ v 27 ∨ ¬ v 2 ∨ v 101 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b189 : v 189 := u11x1 (d20601 v h) b3 b41 b27 (neg2 b2) b101 (neg2 b78) (neg2 b20) b79 (neg2 b76) b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  exact u3x3 (d20412 v h) (neg2 b44) (neg2 b42) (neg2 b20)

theorem d20604 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 157 ∨ v 80 ∨ v 189 ∨ ¬ v 41 ∨ v 266 ∨ v 3 ∨ v 27 ∨ ¬ v 2 ∨ v 124 ∨ v 196 ∨ v 106 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b75 : ¬ v 75 := u11x1 (d20529 v h) (neg2 b29) (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b266 b3 (neg2 b76) b25
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g14.c1691 b27 (neg2 b78) b75 b32
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : v 43 := u13x0 (d20521 v h) b157 b189 b107 (neg2 b2) b80 b79 b124 b196 b266 b3 b106 (neg2 b76)
  exact u9x9 (d20523 v h) (neg2 b43) (neg2 b5) (neg2 b73) (neg2 b2) b80 b79 (neg2 b41) (neg2 b76) b77

theorem d20605 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 34 ∨ v 189 ∨ ¬ v 41 ∨ v 266 ∨ v 3 ∨ v 27 ∨ ¬ v 2 ∨ v 124 ∨ v 196 ∨ v 106 ∨ v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b29 : ¬ v 29 := u17x0 (d20604 v h) b157 b80 b189 (neg2 b41) b266 b3 b27 (neg2 b2) b124 b196 b106 (neg2 b26) (neg2 b78) b79 (neg2 b76) b25
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b75 : ¬ v 75 := u17x3 (d20530 v h) (neg2 b116) b189 b29 (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b124 b266 (neg2 b158) b101 b153 b106 (neg2 b76) b25
  have b32 : v 32 := u5x4 h.g15.c1745 b27 b29 (neg2 b78) b75
  exact u9x9 (d18995 v h) (neg2 b32) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25

theorem d20606 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 214 ∨ v 250 ∨ v 80 ∨ v 67 ∨ v 142 ∨ ¬ v 36 ∨ v 189 ∨ v 178 ∨ ¬ v 41 ∨ v 266 ∨ v 3 ∨ v 27 ∨ ¬ v 2 ∨ v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b75 : ¬ v 75 := u11x1 (d20529 v h) (neg2 b29) (neg2 b2) b80 b79 (neg2 b78) (neg2 b41) b266 b3 (neg2 b76) b25
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b73 : v 73 := u5x1 h.g14.c1691 b27 (neg2 b78) b75 b32
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b23 : v 23 := u7x1 (d20531 v h) (neg2 b73) b214 b250 b142 b178 (neg2 b76)
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  exact u5x5 (d16820 v h) (neg2 b68) b13 b250 b178 b214

theorem d20607 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 67 ∨ v 189 ∨ v 266 ∨ v 27 ∨ ¬ v 2 ∨ v 106 ∨ v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b3 : ¬ v 3 := u10x0 (d20602 v h) (neg2 b2) b106 (neg2 b26) (neg2 b70) (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b41 : v 41 := u10x0 (d20603 v h) b3 b27 (neg2 b2) b101 (neg2 b78) (neg2 b20) b79 (neg2 b76) b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b29 : ¬ v 29 := u19x0 (d20606 v h) b214 b250 b80 b67 b142 (neg2 b36) b189 b178 (neg2 b41) b266 b3 b27 (neg2 b2) b101 (neg2 b78) b79 (neg2 b76) b25
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b24 : ¬ v 24 := u3x0 (d20404 v h) (neg2 b32) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b73 : ¬ v 73 := u7x0 (d20531 v h) b23 b214 b250 b142 b178 (neg2 b76)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d20608 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 266 ∨ v 27 ∨ ¬ v 2 ∨ v 124 ∨ v 196 ∨ v 106 ∨ v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b3 : ¬ v 3 := u10x0 (d20602 v h) (neg2 b2) b106 (neg2 b26) (neg2 b70) (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b41 : v 41 := u10x0 (d20603 v h) b3 b27 (neg2 b2) b101 (neg2 b78) (neg2 b20) b79 (neg2 b76) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b116 : ¬ v 116 := u16x0 (d20605 v h) b34 b189 (neg2 b41) b266 b3 b27 (neg2 b2) b124 b196 b106 b101 (neg2 b78) b79 (neg2 b76) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b80 : v 80 := u13x0 (d20607 v h) b67 b189 b266 b27 (neg2 b2) b106 b101 (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b73 : ¬ v 73 := u10x0 (d20552 v h) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b41) b101 b153 b261 (neg2 b76) b25
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  exact u5x5 h.g14.c1696 b27 b73 (neg2 b78) b31 (neg2 b80)

theorem d20609 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 189 ∨ ¬ v 41 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 79 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d20610 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b27 : ¬ v 27 := u8x0 (d20583 v h) (neg2 b2) (neg2 b26) b160 b124 b196 b106 (neg2 b76)
  have b3 : ¬ v 3 := u10x0 (d20602 v h) (neg2 b2) b106 (neg2 b26) (neg2 b70) (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b41 : v 41 := u10x0 (d20603 v h) b3 b27 (neg2 b2) b101 (neg2 b78) (neg2 b20) b79 (neg2 b76) b25
  have b189 : v 189 := u13x0 (d20608 v h) b266 b27 (neg2 b2) b124 b196 b106 b101 (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b80 : v 80 := u9x0 (d20609 v h) (neg2 b189) (neg2 b41) (neg2 b158) (neg2 b2) (neg2 b17) (neg2 b20) b79 b77
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b73 : ¬ v 73 := u10x0 (d20552 v h) (neg2 b2) (neg2 b80) (neg2 b78) (neg2 b41) b101 b153 b261 (neg2 b76) b25
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u5x3 h.g14.c1690 b27 b73 (neg2 b78) (neg2 b80)
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  exact u7x7 (d16502 v h) b170 b275 b243 b171 b21 b242 (neg2 b74)

theorem d20611 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 3 ∨ v 41 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : v 156 := u9x1 (d20501 v h) b2 b71 b67 (neg2 b17) (neg2 b26) b41 b3 b25
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d20612 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 41 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b115 : ¬ v 115 := u7x0 (d20611 v h) b3 b41 b2 (neg2 b17) (neg2 b26) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  exact u8x8 (d20512 v h) (neg2 b116) b2 b80 (neg2 b26) b41 b3 (neg2 b76) b25

theorem d20613 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 70 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u5x0 (d14912 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d20614 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 4 ∨ ¬ v 46 ∨ v 33 ∨ v 80 ∨ v 42 ∨ v 3 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 101 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b67 : v 67 := u7x1 (d20585 v h) (neg2 b34) b66 b68 (neg2 b17) (neg2 b26) b25
  have b157 : v 157 := u11x7 (d18961 v h) (neg2 b34) b188 b33 (neg2 b26) b80 b68 b2 b3 b25 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d20615 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 46 ∨ v 33 ∨ ¬ v 8 ∨ v 80 ∨ v 3 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 101 ∨ ¬ v 20 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b41 : v 41 := u7x1 (d20612 v h) b3 b2 (neg2 b17) (neg2 b26) (neg2 b76) b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b116 : ¬ v 116 := u15x0 (d20614 v h) (neg2 b5) (neg2 b34) b4 (neg2 b46) b33 b80 b42 b3 b2 (neg2 b17) (neg2 b26) b101 b6 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u7x4 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b66 b25
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u12x0 (d18946 v h) (neg2 b11) (neg2 b34) (neg2 b8) b80 b33 (neg2 b5) (neg2 b26) (neg2 b115) b66 b3 b25
  have b73 : ¬ v 73 := u8x3 (d20486 v h) b19 (neg2 b87) b43 b124 b196 b266 (neg2 b76)
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  exact u3x3 (d17353 v h) b73 b106 b107

end Cached8101.EightSquare
