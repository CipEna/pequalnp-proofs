import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup44

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21436 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 33 ∨ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b13 : v 13 := u4x0 (d19536 v h) b39 b189 b153
  have b111 : v 111 := u5x3 (d17375 v h) b20 (neg2 b73) b110 b112
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b27 : v 27 := u16x0 (d21433 v h) b19 (neg2 b111) b39 b192 b120 b228 b156 b75 b80 (neg2 b5) b6 b33 (neg2 b34) b2 b3
  have b4 : v 4 := u8x0 (d21434 v h) (neg2 b27) (neg2 b79) (neg2 b5) b6 b2 b3 b26
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  have b68 : v 68 := u8x0 (d21435 v h) b14 (neg2 b4) b39 b33 (neg2 b34) b66 b3
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b71 : v 71 := u6x2 (d18890 v h) (neg2 b68) b156 b2 b3 (neg2 b70)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  exact u3x3 h.g23.c3211 (neg2 b115) (neg2 b71) b3

theorem d21437 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 19 ∨ ¬ v 24 ∨ v 111 ∨ ¬ v 80 ∨ v 266 ∨ v 6 ∨ v 81 ∨ v 69 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  exact u5x5 h.g19.c2513 b50 b69 b54 b71 b56

theorem d21438 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 111 ∨ v 6 ∨ ¬ v 70 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g10.c1120 b6 (neg2 b70) b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u5x5 (d17375 v h) b20 (neg2 b73) b110 b111 b112

theorem d21439 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 27 ∨ ¬ v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 2 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u7x2 (d12376 v h) b71 b2 b26 (neg2 b27) (neg2 b5) b69
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b41 : v 41 := u5x2 (d19635 v h) (neg2 b72) b4 b3 (neg2 b70)
  have b194 : ¬ v 194 := u5x0 (d16369 v h) b305 b4 b11 b2
  have b230 : ¬ v 230 := u5x0 (d16371 v h) b305 b2 b4 b11
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d21440 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 111 ∨ v 106 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  exact u5x5 (d17375 v h) b20 (neg2 b73) b110 b111 b112

theorem d21441 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 5 ∨ v 6 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b80 : v 80 := u10x0 (d21436 v h) (neg2 b5) b6 b33 b2 b21 b189 b3 b20 b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b27 : v 27 := u10x0 (d21437 v h) b19 (neg2 b24) b111 (neg2 b80) b266 b6 b81 b69 (neg2 b17)
  have b75 : v 75 := u6x0 (d21438 v h) b76 b111 b6 (neg2 b70) b20
  have b4 : v 4 := u8x0 (d21439 v h) (neg2 b27) (neg2 b80) (neg2 b5) b6 b2 b3 b26
  have b107 : v 107 := u4x0 (d21440 v h) b111 b106 b20
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u7x2 (d12376 v h) b71 b2 b26 (neg2 b27) (neg2 b5) b69
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b12 : v 12 := u6x0 (d13553 v h) b174 b246 b210 (neg2 b72) b11
  exact u4x4 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d21442 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u10x0 (d21436 v h) (neg2 b5) b6 b33 b2 b21 b189 b3 b20 b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b79 : v 79 := u8x0 (d21441 v h) (neg2 b5) b6 b21 b189 b3 b20 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b41 : v 41 := u9x6 (d19403 v h) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b3 b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u3x3 (d20384 v h) (neg2 b42) (neg2 b41) (neg2 b17)

theorem d21443 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b5 : ¬ v 5 := u7x0 (d21442 v h) b6 b21 b189 b3 b20 (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b43 : v 43 := u5x1 (d18515 v h) b5 b266 b2 b6
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b19 : ¬ v 19 := u3x1 (d20431 v h) (neg2 b34) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b80 : v 80 := u5x4 h.g13.c1493 b20 b21 b78 (neg2 b75)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b27 : v 27 := u10x0 (d21437 v h) b19 (neg2 b24) b111 (neg2 b80) b266 b6 b81 b69 (neg2 b17)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d21444 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 67 ∨ ¬ v 37 ∨ ¬ v 24 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b64 : ¬ v 64 := u3x2 (d20394 v h) (neg2 b24) (neg2 b58)
  exact u5x5 h.g20.c2793 b57 b61 b66 b67 b64

theorem d21445 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 27 ∨ ¬ v 5 ∨ v 79 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b6 : v 6 := u6x0 (d21443 v h) b21 b189 b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u5x4 (d16165 v h) b107 b111 b27 b110
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b4 : ¬ v 4 := u6x2 (d19692 v h) (neg2 b6) (neg2 b10) (neg2 b34) b189 b153
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b29 : ¬ v 29 := u4x0 h.g6.c527 (neg2 b30) (neg2 b37) (neg2 b38)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b58 : ¬ v 58 := u7x0 (d21444 v h) b67 (neg2 b37) (neg2 b24) (neg2 b34) b66 (neg2 b17)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b244 : ¬ v 244 := u5x2 (d17293 v h) (neg2 b74) b21 b243 b242
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b287 : v 287 := u5x4 (d16929 v h) b244 (neg2 b77) b286 b285
  have b208 : v 208 := u2x1 h.g47.c6644 (neg2 b287)
  have b220 : ¬ v 220 := u3x1 h.g47.c6651 (neg2 b287) b32
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b148 : v 148 := u4x0 h.g44.c6072 b184 b220 b256
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u5x5 (d17382 v h) b32 (neg2 b148) b271 b272 b270

theorem d21446 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 125 ∨ v 161 ∨ v 197 ∨ v 162 ∨ v 126 ∨ v 198 ∨ v 27 ∨ v 19 ∨ v 111 ∨ v 81 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u5x4 (d16165 v h) b107 b111 b27 b110
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d21447 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 107 ∨ v 16 ∨ ¬ v 5 ∨ ¬ v 24 ∨ ¬ v 80 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 2 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b58 : ¬ v 58 := u7x0 (d21444 v h) b67 (neg2 b37) (neg2 b24) (neg2 b34) b66 (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b72 : ¬ v 72 := u6x1 (d17389 v h) b33 (neg2 b6) b3 b9 (neg2 b107)
  have b41 : ¬ v 41 := u7x0 (d16843 v h) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72
  exact u6x6 (d21396 v h) b58 (neg2 b30) b72 b41 b71 b3

theorem d21448 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 16 ∨ ¬ v 5 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b10 : ¬ v 10 := u6x1 (d19692 v h) (neg2 b6) (neg2 b4) (neg2 b34) b189 b153
  have b8 : v 8 := u5x0 h.g12.c1248 b10 b78 b79 b16
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  exact u4x4 (d19599 v h) b7 b36 b189 b153

theorem d21449 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 5 ∨ v 79 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b6 : v 6 := u6x0 (d21443 v h) b21 b189 b3 b20 (neg2 b17)
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b4 : ¬ v 4 := u8x0 (d21448 v h) b16 (neg2 b5) b79 (neg2 b6) (neg2 b34) b189 b153
  have b107 : ¬ v 107 := u11x1 (d21447 v h) b4 b16 (neg2 b5) (neg2 b24) (neg2 b80) (neg2 b6) (neg2 b34) b2 b3 (neg2 b17)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b75 : v 75 := u9x0 (d21445 v h) b27 (neg2 b5) b79 b21 b189 b3 b20 (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  exact u12x12 (d21446 v h) b107 b125 b161 b197 b162 b126 b198 b27 b19 b111 b81 b101

theorem d21450 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 79 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b6 : v 6 := u6x0 (d21443 v h) b21 b189 b3 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b4 : ¬ v 4 := u8x0 (d21448 v h) b16 (neg2 b5) b79 (neg2 b6) (neg2 b34) b189 b153
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b12 : ¬ v 12 := u6x2 (d19441 v h) (neg2 b37) (neg2 b6) b189 (neg2 b10) b153
  have b27 : v 27 := u8x0 (d21449 v h) (neg2 b5) b79 b21 b189 b3 b20 (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b41 : v 41 := u5x2 (d16370 v h) b11 b2 b3 b4
  have b194 : ¬ v 194 := u5x0 (d16369 v h) b305 b4 b11 b2
  have b46 : v 46 := u5x0 (d16472 v h) b11 b12 b194 b2
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d21451 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u6x0 (d21443 v h) b21 b189 b3 b20 (neg2 b17)
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b5 : ¬ v 5 := u7x0 (d21450 v h) b79 b21 b189 b3 b20 (neg2 b17)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b58 : ¬ v 58 := u7x0 (d21444 v h) b67 (neg2 b37) (neg2 b24) (neg2 b34) b66 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b41 : ¬ v 41 := u7x0 (d16843 v h) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72
  exact u6x6 (d21396 v h) b58 (neg2 b30) b72 b41 b71 b3

theorem d21452 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 12 ∨ ¬ v 37 ∨ ¬ v 30 ∨ v 68 ∨ ¬ v 88 ∨ v 72 ∨ v 4 ∨ ¬ v 34 ∨ v 66 ∨ v 122 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b71 : ¬ v 71 := u6x0 (d11220 v h) b41 b4 b122 b3 b12
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d21453 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 14 ∨ v 39 ∨ ¬ v 79 ∨ ¬ v 6 ∨ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b12 : ¬ v 12 := u6x2 (d19441 v h) (neg2 b37) (neg2 b6) b189 (neg2 b10) b153
  have b41 : v 41 := u13x0 (d21452 v h) b12 (neg2 b37) (neg2 b30) b68 (neg2 b88) b72 b4 (neg2 b34) b66 b122 b3 (neg2 b17)
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u6x6 (d19679 v h) b12 b46 (neg2 b71) b4 b122 b3

theorem d21454 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 6 ∨ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b13 : v 13 := u4x0 (d19536 v h) b39 b189 b153
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b4 : v 4 := u9x0 (d21453 v h) b14 b39 (neg2 b79) (neg2 b6) b2 b189 b3 (neg2 b17)
  have b10 : ¬ v 10 := u6x1 (d19692 v h) (neg2 b6) (neg2 b4) (neg2 b34) b189 b153
  have b68 : v 68 := u8x0 (d21435 v h) b14 (neg2 b4) b39 b33 (neg2 b34) b66 b3
  have b16 : v 16 := u5x4 h.g10.c1101 b3 b10 (neg2 b70) b14
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  exact u6x6 (d14366 v h) b153 (neg2 b16) b15 b2 (neg2 b4) (neg2 b68)

theorem d21455 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 79 ∨ ¬ v 34 ∨ v 2 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b41 : v 41 := u9x6 (d19403 v h) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b3 b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u3x3 (d20384 v h) (neg2 b42) (neg2 b41) (neg2 b17)

theorem d21456 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b2 : ¬ v 2 := u6x0 (d21432 v h) b21 b189 b3 b20 (neg2 b17)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b6 : v 6 := u6x0 (d21443 v h) b21 b189 b3 b20 (neg2 b17)
  have b79 : v 79 := u6x0 (d21451 v h) b21 b189 b3 b20 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b80 : ¬ v 80 := u6x0 (d21455 v h) (neg2 b79) (neg2 b34) b2 b3 (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b5 : ¬ v 5 := u8x1 (d21454 v h) b39 (neg2 b79) (neg2 b6) b2 b189 b3 (neg2 b17)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b41 : ¬ v 41 := u8x6 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b25)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d21458 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 80 ∨ ¬ v 2 ∨ v 79 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  exact u5x5 h.g21.c3034 b60 b61 b78 b79 b80

theorem d21459 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 34 ∨ ¬ v 2 ∨ v 79 ∨ ¬ v 21 ∨ ¬ v 158 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b50 : v 50 := u5x3 h.g36.c4599 b26 b34 (neg2 b158) b58
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21460 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ ¬ v 107 ∨ v 71 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 226 ∨ v 190 ∨ v 154 ∨ v 34 ∨ ¬ v 2 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b41 : v 41 := u10x2 (d18993 v h) b42 (neg2 b87) b4 b190 b226 b193 b229 b3 (neg2 b70)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  exact u7x7 (d19667 v h) b71 b42 b72 (neg2 b41) b26 b69 (neg2 b25)

theorem d21461 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 369 ∨ ¬ v 80 ∨ v 285 ∨ ¬ v 77 ∨ v 29 ∨ ¬ v 158 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b287 : ¬ v 287 := u3x0 h.g47.c6646 (neg2 b194) b26
  have b371 : ¬ v 371 := u3x0 h.g54.c7342 (neg2 b194) b26
  have b244 : v 244 := u5x0 (d16929 v h) (neg2 b77) b286 b285 b287
  exact u6x6 (d17081 v h) (neg2 b244) b29 b371 b369 (neg2 b80) b370

theorem d21462 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 194 ∨ ¬ v 30 ∨ v 71 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b41 : ¬ v 41 := u7x0 (d16843 v h) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21463 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 157 ∨ v 154 ∨ v 34 ∨ ¬ v 21 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b4 : ¬ v 4 := u3x2 (d20425 v h) (neg2 b10) (neg2 b21)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d21464 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 72 ∨ ¬ v 80 ∨ v 81 ∨ v 285 ∨ v 146 ∨ v 73 ∨ ¬ v 77 ∨ v 24 ∨ v 111 ∨ v 29 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b107 : v 107 := u4x0 (d21440 v h) b111 b106 b20
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b194 : v 194 := u6x1 (d21462 v h) b72 (neg2 b30) b71 b3 (neg2 b17)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b369 : v 369 := u8x1 (d21461 v h) (neg2 b194) (neg2 b80) b285 (neg2 b77) b29 (neg2 b158) b26
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  exact u2x2 h.g54.c7324 (neg2 b369) b148

theorem d21465 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 72 ∨ ¬ v 80 ∨ v 81 ∨ v 285 ∨ ¬ v 77 ∨ v 34 ∨ v 29 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b194 : v 194 := u6x1 (d21462 v h) b72 (neg2 b30) b71 b3 (neg2 b17)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b369 : v 369 := u8x1 (d21461 v h) (neg2 b194) (neg2 b80) b285 (neg2 b77) b29 (neg2 b158) b26
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  exact u2x2 h.g54.c7324 (neg2 b369) b148

theorem d21466 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ ¬ v 80 ∨ v 34 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b41 : ¬ v 41 := u7x0 (d16843 v h) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72
  have b194 : v 194 := u6x1 (d21462 v h) b72 (neg2 b30) b71 b3 (neg2 b17)
  have b230 : ¬ v 230 := u5x4 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b194)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d21467 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b21 : v 21 := u5x0 (d21456 v h) b189 b3 b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b34 : ¬ v 34 := u5x0 (d20428 v h) (neg2 b2) b153 b189 (neg2 b21)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b77 : v 77 := u5x1 h.g13.c1438 b20 b78 b79 b24
  have b73 : ¬ v 73 := u5x1 h.g13.c1465 b20 b78 b79 b24
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b80 : v 80 := u7x0 (d21459 v h) b34 (neg2 b2) b79 (neg2 b21) (neg2 b158) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b72 : ¬ v 72 := u6x0 (d21463 v h) b157 b154 b34 (neg2 b21) b3
  have b6 : v 6 := u14x0 (d21464 v h) b72 (neg2 b80) b81 b285 b146 b73 (neg2 b77) b24 b111 b29 b3 b20 (neg2 b17)
  have b4 : v 4 := u10x0 (d21465 v h) b72 (neg2 b80) b81 b285 (neg2 b77) b34 b29 b3 (neg2 b17)
  have b10 : ¬ v 10 := u6x4 (d19450 v h) (neg2 b6) b189 (neg2 b4) (neg2 b2) b153
  have b71 : v 71 := u6x0 (d21466 v h) b72 (neg2 b80) b34 b3 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d21468 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 6 ∨ ¬ v 9 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b42 : v 42 := u8x4 (d20854 v h) b3 (neg2 b9) (neg2 b68) (neg2 b115) (neg2 b17) b2 b6
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  exact u3x3 (d20384 v h) (neg2 b42) (neg2 b41) (neg2 b17)

theorem d21469 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 73 ∨ v 80 ∨ ¬ v 9 ∨ v 37 ∨ ¬ v 34 ∨ v 2 ∨ v 79 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b156 : ¬ v 156 := u8x0 (d21468 v h) b6 (neg2 b9) b37 b33 b2 b3 (neg2 b17)
  have b157 : v 157 := u9x0 (d19372 v h) b156 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  exact u7x7 (d16843 v h) (neg2 b41) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72

theorem d21470 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 80 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 79 ∨ ¬ v 21 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : v 44 := u7x1 (d15117 v h) b79 b78 b80 b20 (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g7.c638 (neg2 b36) (neg2 b40) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g18.c2242 b42 b45 b46 b71 b48

theorem d21471 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d21456 v h) b189 b3 b20 (neg2 b17)
  have b2 : ¬ v 2 := u6x0 (d21467 v h) b79 b189 b3 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b6 : v 6 := u10x0 (d21469 v h) b73 b80 (neg2 b9) b37 (neg2 b34) b2 b79 b3 (neg2 b17)
  have b156 : ¬ v 156 := u10x0 (d21470 v h) b80 b37 b33 b2 b79 (neg2 b21) b3 b20 (neg2 b17)
  have b157 : v 157 := u9x0 (d19372 v h) b156 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b8 : ¬ v 8 := u9x0 (d20940 v h) (neg2 b7) (neg2 b9) (neg2 b39) b68 b3 (neg2 b70) b189 (neg2 b6)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b4 : ¬ v 4 := u3x2 (d20425 v h) (neg2 b10) (neg2 b21)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b44 : v 44 := u7x1 (d15117 v h) b79 b78 b80 b20 (neg2 b41) (neg2 b17)
  have b71 : v 71 := u8x0 (d15197 v h) b72 (neg2 b77) b26 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b46 : v 46 := u7x6 (d14521 v h) b3 b4 b12 (neg2 b11) (neg2 b157) (neg2 b71)
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d21472 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 157 ∨ ¬ v 34 ∨ v 2 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b41 : v 41 := u9x6 (d19403 v h) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b3 b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u3x3 (d20384 v h) (neg2 b42) (neg2 b41) (neg2 b17)

theorem d21473 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u5x0 (d21456 v h) b189 b3 b20 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b2 : ¬ v 2 := u6x0 (d21467 v h) b79 b189 b3 b20 (neg2 b17)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b80 : v 80 := u6x0 (d21471 v h) b79 b189 b3 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b156 : v 156 := u6x0 (d21472 v h) b157 (neg2 b34) b2 b3 (neg2 b17)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b6 : v 6 := u8x1 (d21468 v h) (neg2 b156) (neg2 b9) b37 b33 b2 b3 (neg2 b17)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b10 : v 10 := u7x1 (d20970 v h) b3 (neg2 b9) b42 (neg2 b68) b2 (neg2 b115)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21474 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 30 ∨ v 72 ∨ v 41 ∨ v 34 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b194 : v 194 := u6x1 (d21462 v h) b72 (neg2 b30) b71 b3 (neg2 b17)
  have b230 : ¬ v 230 := u5x4 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b194)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d21475 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 157 ∨ v 34 ∨ ¬ v 79 ∨ ¬ v 21 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u6x0 (d21463 v h) b157 b154 b34 (neg2 b21) b3
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b71 : v 71 := u7x0 (d21474 v h) (neg2 b30) b72 b41 b34 b3 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d21476 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 2 ∨ ¬ v 21 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d21477 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 154 ∨ v 34 ∨ ¬ v 79 ∨ ¬ v 21 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b41 : v 41 := u7x0 (d21475 v h) b157 b34 (neg2 b79) (neg2 b21) b3 (neg2 b17)
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d21478 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 157 ∨ ¬ v 21 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  exact u3x3 (d20425 v h) (neg2 b10) (neg2 b21) (neg2 b4)

theorem d21479 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b79 : v 79 := u5x0 (d21473 v h) b189 b3 b20 (neg2 b17)
  have b21 : v 21 := u5x0 (d21456 v h) b189 b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b34 : ¬ v 34 := u5x0 (d20428 v h) (neg2 b2) b153 b189 (neg2 b21)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b157 : v 157 := u7x0 (d21477 v h) b154 b34 (neg2 b79) (neg2 b21) b3 (neg2 b17)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b72 : ¬ v 72 := u4x0 (d21478 v h) (neg2 b157) (neg2 b21) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b41 : ¬ v 41 := u8x6 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b25)
  exact u7x7 (d21474 v h) b71 (neg2 b30) b72 b41 b34 b3 (neg2 b17)

theorem d21480 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u5x0 (d21456 v h) b189 b3 b20 (neg2 b17)
  have b79 : v 79 := u5x0 (d21473 v h) b189 b3 b20 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b2 : ¬ v 2 := u5x0 (d21479 v h) b189 b3 b20 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b80 : ¬ v 80 := u6x0 (d21455 v h) (neg2 b79) (neg2 b34) b2 b3 (neg2 b17)
  have b157 : v 157 := u6x1 (d21472 v h) b156 (neg2 b34) b2 b3 (neg2 b17)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b72 : ¬ v 72 := u4x0 (d21478 v h) (neg2 b157) (neg2 b21) b3
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b73 : ¬ v 73 := u5x1 h.g13.c1487 b20 b22 b23 b80
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b71 : v 71 := u7x3 (d16843 v h) (neg2 b41) (neg2 b30) b69 (neg2 b25) (neg2 b17) b72
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b4 : ¬ v 4 := u3x2 (d20425 v h) (neg2 b10) (neg2 b21)
  exact u6x6 (d19679 v h) b12 b46 (neg2 b71) b4 b122 b3

theorem d21481 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 24 ∨ v 79 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b16 : ¬ v 16 := u3x1 (d20392 v h) (neg2 b24) (neg2 b4)
  exact u7x7 (d21388 v h) b79 b48 b16 (neg2 b42) (neg2 b4) b15 (neg2 b2)

theorem d21483 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 48 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 80 ∨ v 69 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b46 : v 46 := u5x2 h.g17.c2188 b42 b69 b71 b48
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d21484 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 21 ∨ ¬ v 2 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b41 : v 41 := u6x0 (d21481 v h) (neg2 b24) b79 (neg2 b2) (neg2 b189) b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b71 : v 71 := u7x0 (d21483 v h) b48 b42 (neg2 b41) (neg2 b80) b69 b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  exact u6x6 (d20727 v h) (neg2 b24) b153 (neg2 b17) (neg2 b33) (neg2 b49) (neg2 b2)

theorem d21485 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 23 ∨ v 34 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b194 : ¬ v 194 := u5x3 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  have b39 : v 39 := u5x1 h.g43.c5903 b14 b47 b194 b63
  exact u4x4 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d21486 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 77 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b49 : ¬ v 49 := u8x2 (d20745 v h) (neg2 b17) b153 (neg2 b33) b80 (neg2 b41) (neg2 b2) b77
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d21487 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 47 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 79 ∨ v 69 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d21488 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 34 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b41 : v 41 := u6x0 (d21485 v h) (neg2 b23) b34 (neg2 b189) b3 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b72 : v 72 := u7x0 (d21487 v h) b47 b42 (neg2 b41) (neg2 b79) b69 b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b33 : v 33 := u4x1 (d19447 v h) (neg2 b72) (neg2 b189) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b49 : ¬ v 49 := u6x1 (d20636 v h) (neg2 b23) (neg2 b33) (neg2 b41) (neg2 b2) (neg2 b17)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d21489 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 24 ∨ v 34 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b64 : ¬ v 64 := u4x3 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b57)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b194 : ¬ v 194 := u5x3 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b16 : ¬ v 16 := u3x1 (d20392 v h) (neg2 b24) (neg2 b4)
  have b40 : v 40 := u5x1 h.g44.c6228 b16 b48 b194 b64
  exact u4x4 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d21490 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 21 ∨ ¬ v 2 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b79 : v 79 := u6x0 (d21484 v h) b21 (neg2 b2) b3 b20 (neg2 b17)
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b23 : ¬ v 23 := u7x0 (d21488 v h) b34 (neg2 b79) (neg2 b2) (neg2 b189) b3 (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1498 b20 b21 b78 b23
  have b80 : v 80 := u5x4 h.g13.c1496 b20 b21 b78 b23
  have b41 : v 41 := u6x0 (d21489 v h) (neg2 b24) b34 (neg2 b189) b3 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b71 : v 71 := u7x0 (d21483 v h) b48 b42 (neg2 b41) (neg2 b80) b69 b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  exact u6x6 (d20727 v h) (neg2 b24) b153 (neg2 b17) (neg2 b33) (neg2 b49) (neg2 b2)

theorem d21491 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 33 ∨ ¬ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d21492 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 2 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u6x0 (d21484 v h) b21 (neg2 b2) b3 b20 (neg2 b17)
  have b34 : v 34 := u6x0 (d21490 v h) b21 (neg2 b2) b3 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b41 : ¬ v 41 := u8x6 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b25)
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21493 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ ¬ v 21 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b61 : ¬ v 61 := u4x3 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b194 : ¬ v 194 := u5x3 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b37 : v 37 := u5x1 h.g40.c5253 b10 b45 b194 b61
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d21494 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 80 ∨ v 34 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  exact u6x6 (d21466 v h) b71 b72 (neg2 b80) b34 b3 (neg2 b17)

theorem d21495 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 33 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 80 ∨ v 34 ∨ v 69 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b48 : v 48 := u7x1 (d21483 v h) b71 b42 (neg2 b41) (neg2 b80) b69 b26
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g7.c623 (neg2 b33) (neg2 b41) (neg2 b48)
  exact u5x5 h.g15.c1863 b34 b69 b38 b71 b40

theorem d21496 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 79 ∨ ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u7x0 (d21459 v h) b34 (neg2 b2) b79 (neg2 b21) (neg2 b158) b26
  have b41 : v 41 := u6x0 (d21493 v h) b34 (neg2 b21) (neg2 b189) b3 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : v 33 := u6x0 (d21494 v h) (neg2 b80) b34 (neg2 b189) b3 (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b53 : v 53 := u4x0 (d19513 v h) b37 b153 b9
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  have b71 : v 71 := u8x0 (d21495 v h) (neg2 b33) b42 (neg2 b41) (neg2 b80) b34 b69 b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d21497 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 9 ∨ ¬ v 21 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b53 : v 53 := u4x0 (d19513 v h) b37 b153 b9
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  have b41 : ¬ v 41 := u7x0 (d16843 v h) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72
  have b50 : ¬ v 50 := u3x1 (d20397 v h) (neg2 b53) (neg2 b21)
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  exact u4x4 (d20876 v h) b49 b50 b3 b41

theorem d21498 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  exact u8x8 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)

theorem d21499 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b34 : ¬ v 34 := u6x0 (d21497 v h) b9 (neg2 b21) (neg2 b189) b3 (neg2 b17)
  have b41 : v 41 := u6x0 (d21493 v h) b34 (neg2 b21) (neg2 b189) b3 (neg2 b17)
  have b79 : v 79 := u7x1 (d21496 v h) b34 (neg2 b21) (neg2 b2) (neg2 b189) b3 (neg2 b17)
  have b33 : v 33 := u6x0 (d21498 v h) (neg2 b79) (neg2 b41) (neg2 b189) b3 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b72 : v 72 := u8x0 (d15173 v h) (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)
  have b80 : ¬ v 80 := u8x4 (d21495 v h) b71 (neg2 b33) b42 (neg2 b41) b34 b69 b26
  have b157 : ¬ v 157 := u4x1 (d21478 v h) (neg2 b72) (neg2 b21) b3
  have b77 : v 77 := u8x1 (d21486 v h) (neg2 b72) (neg2 b41) b80 (neg2 b2) (neg2 b189) b3 (neg2 b17)
  have b154 : v 154 := u7x1 (d21477 v h) b157 b34 (neg2 b79) (neg2 b21) b3 (neg2 b17)
  exact u3x3 h.g25.c3462 (neg2 b154) (neg2 b77) b26

theorem d21500 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b21 : v 21 := u5x0 (d21492 v h) (neg2 b2) b3 b20 (neg2 b17)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b34 : ¬ v 34 := u6x0 (d21497 v h) b9 (neg2 b21) (neg2 b189) b3 (neg2 b17)
  have b41 : v 41 := u6x0 (d21493 v h) b34 (neg2 b21) (neg2 b189) b3 (neg2 b17)
  have b79 : v 79 := u7x1 (d21496 v h) b34 (neg2 b21) (neg2 b2) (neg2 b189) b3 (neg2 b17)
  have b33 : v 33 := u6x0 (d21498 v h) (neg2 b79) (neg2 b41) (neg2 b189) b3 (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b53 : v 53 := u4x0 (d19513 v h) b37 b153 b9
  have b49 : ¬ v 49 := u4x2 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b53)
  have b71 : v 71 := u6x0 (d21499 v h) (neg2 b21) (neg2 b2) (neg2 b189) b3 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d21501 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 21 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b2 : ¬ v 2 := u4x0 (d21500 v h) b3 b20 (neg2 b17)
  have b41 : v 41 := u4x2 (d20497 v h) (neg2 b189) b2 b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b71 : v 71 := u7x0 (d21483 v h) b48 b42 (neg2 b41) (neg2 b80) b69 b26
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b33 : v 33 := u4x1 (d21491 v h) (neg2 b71) (neg2 b189) b3
  have b16 : ¬ v 16 := u3x1 (d20392 v h) (neg2 b24) (neg2 b4)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  exact u4x4 (d19501 v h) (neg2 b194) b34 b2 (neg2 b158)

theorem d21502 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b2 : ¬ v 2 := u4x0 (d21500 v h) b3 b20 (neg2 b17)
  have b41 : v 41 := u4x2 (d20497 v h) (neg2 b189) b2 b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21501 v h) b21 b3 b20 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b33 : v 33 := u6x0 (d21498 v h) (neg2 b79) (neg2 b41) (neg2 b189) b3 (neg2 b17)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b14 : v 14 := u5x0 h.g43.c5853 b122 b47 b55 b230
  have b72 : v 72 := u7x0 (d21487 v h) b47 b42 (neg2 b41) (neg2 b79) b69 b26
  have b4 : ¬ v 4 := u3x2 (d20420 v h) (neg2 b23) (neg2 b14)
  exact u4x4 (d13114 v h) b4 (neg2 b72) b156 b2

theorem d21503 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 29 ∨ ¬ v 41 ∨ ¬ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  exact u7x7 (d16843 v h) (neg2 b41) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72

theorem d21504 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : v 189 := u4x0 (d21480 v h) b3 b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b2 : ¬ v 2 := u4x0 (d21500 v h) b3 b20 (neg2 b17)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b41 : v 41 := u4x2 (d20497 v h) (neg2 b189) b2 b3
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b21 : v 21 := u4x0 (d21502 v h) b3 b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b33 : v 33 := u6x0 (d21503 v h) b29 (neg2 b41) (neg2 b189) b3 (neg2 b17)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b53 : v 53 := u5x3 h.g41.c5420 b29 b37 b45 (neg2 b244)
  exact u3x3 (d20397 v h) (neg2 b53) (neg2 b50) (neg2 b21)

theorem d21505 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 184 ∨ ¬ v 87 ∨ v 218 ∨ v 254 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21506 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 242 ∨ v 206 ∨ ¬ v 66 ∨ v 207 ∨ v 243 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b244 : ¬ v 244 := u5x2 (d17290 v h) (neg2 b66) b9 b243 b242
  have b208 : ¬ v 208 := u5x2 (d17242 v h) (neg2 b66) b9 b207 b206
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d21508 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 151 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b151 : v 151 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b49 : v 49 := u3x2 h.g25.c3447 (neg2 b151) (neg2 b91)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d21509 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 72 ∨ v 71 ∨ v 69 ∨ v 33 ∨ v 16 ∨ v 15 ∨ v 121 ∨ ¬ v 24 ∨ v 34 ∨ v 189 ∨ v 4 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b48 : v 48 := u6x0 (d21505 v h) b184 (neg2 b87) b218 b254 b15
  have b42 : ¬ v 42 := u3x1 (d20387 v h) (neg2 b48) (neg2 b24)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b40 : ¬ v 40 := u4x1 h.g7.c643 (neg2 b38) (neg2 b46) (neg2 b48)
  have b153 : v 153 := u4x3 (d19517 v h) b15 b40 b189
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b91 : ¬ v 91 := u4x0 (d21508 v h) (neg2 b151) (neg2 b156) (neg2 b17)
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b255 : v 255 := u4x3 (d17313 v h) b15 (neg2 b256) b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b57 : v 57 := u3x2 h.g25.c3448 (neg2 b151) (neg2 b95)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21511 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 45 ∨ ¬ v 42 ∨ ¬ v 120 ∨ ¬ v 7 ∨ ¬ v 24 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  have b56 : ¬ v 56 := u3x1 (d20401 v h) (neg2 b50) (neg2 b24)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  exact u5x5 h.g20.c2714 b52 b53 b78 (neg2 b91) b56

theorem d21512 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 116 ∨ v 91 ∨ ¬ v 45 ∨ ¬ v 42 ∨ v 67 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b53 : v 53 := u5x1 h.g19.c2475 b49 (neg2 b90) b67 b68
  exact u4x4 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50) (neg2 b53)

theorem d21513 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 72 ∨ ¬ v 30 ∨ v 71 ∨ v 69 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d21514 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 49 ∨ ¬ v 120 ∨ v 182 ∨ v 218 ∨ v 254 ∨ v 82 ∨ v 101 ∨ ¬ v 24 ∨ v 79 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  have b91 : ¬ v 91 := u7x0 (d21511 v h) (neg2 b45) (neg2 b42) (neg2 b120) (neg2 b7) (neg2 b24) (neg2 b2)
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b116 : ¬ v 116 := u7x1 (d21512 v h) b49 b91 (neg2 b45) (neg2 b42) b67 b101
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b255 : v 255 := u4x3 (d17313 v h) b15 (neg2 b256) b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21515 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 30 ∨ v 71 ∨ v 69 ∨ v 33 ∨ v 16 ∨ v 157 ∨ v 121 ∨ ¬ v 24 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ v 4 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u13x0 (d21509 v h) b72 b71 b69 b33 b16 b15 b121 (neg2 b24) b34 b189 b4 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b49 : ¬ v 49 := u6x0 (d21513 v h) b72 (neg2 b30) b71 b69 (neg2 b17)
  have b42 : ¬ v 42 := u13x0 (d21514 v h) b49 (neg2 b120) b182 b218 b254 b82 b101 (neg2 b24) b79 b41 (neg2 b2) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b255 : v 255 := u4x3 (d17313 v h) b15 (neg2 b256) b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21516 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 48 ∨ v 218 ∨ v 254 ∨ ¬ v 70 ∨ v 15 ∨ ¬ v 80 ∨ v 154 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b371 : v 371 := u5x1 (d17076 v h) b256 b369 (neg2 b80) b370
  exact u2x2 h.g54.c7340 (neg2 b371) b220

theorem d21517 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 30 ∨ v 71 ∨ v 69 ∨ ¬ v 24 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  exact u5x5 h.g19.c2513 b50 b69 b54 b71 b56

theorem d21518 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 49 ∨ v 182 ∨ v 218 ∨ v 254 ∨ v 82 ∨ v 101 ∨ v 118 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 2 ∨ v 4 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b120 : ¬ v 120 := u13x2 (d21514 v h) (neg2 b42) b49 b182 b218 b254 b82 b101 (neg2 b24) b79 b41 (neg2 b2) (neg2 b17)
  have b158 : ¬ v 158 := u10x0 (d21516 v h) b48 b218 b254 (neg2 b70) b15 (neg2 b80) b154 b4 b26
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d21519 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 140 ∨ v 194 ∨ v 122 ∨ ¬ v 87 ∨ v 89 ∨ v 211 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b248 : ¬ v 248 := u5x4 h.g41.c5523 b12 b122 b46 b194
  have b210 : ¬ v 210 := u3x0 h.g29.c3828 (neg2 b87) b46
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  exact u4x4 (d17248 v h) b89 (neg2 b212) b211 b210

theorem d21520 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 42 ∨ v 49 ∨ ¬ v 72 ∨ v 12 ∨ v 71 ∨ v 218 ∨ v 254 ∨ v 69 ∨ v 33 ∨ v 15 ∨ ¬ v 80 ∨ v 34 ∨ v 41 ∨ v 189 ∨ v 4 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b48 : v 48 := u10x1 (d21516 v h) (neg2 b158) b218 b254 (neg2 b70) b15 (neg2 b80) b154 b4 b26
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b46 : v 46 := u8x0 (d21519 v h) b140 b194 b122 (neg2 b87) b89 b211 b12
  have b40 : ¬ v 40 := u4x1 h.g7.c643 (neg2 b38) (neg2 b46) (neg2 b48)
  have b153 : v 153 := u4x3 (d19517 v h) b15 b40 b189
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b91 : ¬ v 91 := u4x0 (d21508 v h) (neg2 b151) (neg2 b156) (neg2 b17)
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b248 : v 248 := u4x0 (d16999 v h) (neg2 b90) b324 b323
  have b363 : ¬ v 363 := u2x0 h.g54.c7274 b220
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  exact u6x6 (d17066 v h) b4 (neg2 b158) (neg2 b72) b364 b363 b361

theorem d21521 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 69 ∨ v 33 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b72 : v 72 := u16x0 (d21515 v h) (neg2 b30) b71 b69 b33 b16 b157 b121 (neg2 b24) b79 b34 b41 (neg2 b2) b189 b4 (neg2 b17)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b49 : ¬ v 49 := u6x0 (d21517 v h) (neg2 b30) b71 b69 (neg2 b24) (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b42 : ¬ v 42 := u15x0 (d21518 v h) b49 b182 b218 b254 b82 b101 b118 (neg2 b24) (neg2 b80) b79 b41 (neg2 b2) b4 (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b158 : ¬ v 158 := u17x0 (d21520 v h) b42 b49 (neg2 b72) b12 b71 b218 b254 b69 b33 b15 (neg2 b80) b34 b41 b189 b4 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b363 : ¬ v 363 := u2x0 h.g54.c7274 b220
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  exact u5x5 (d17062 v h) b184 (neg2 b72) b364 b363 b361

theorem d21522 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 33 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u12x0 (d21521 v h) b69 b33 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d21523 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 8 ∨ v 118 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b77 : v 77 := u5x1 h.g18.c2332 b44 b78 b79 b48
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b158 : ¬ v 158 := u10x0 (d21516 v h) b48 b218 b254 (neg2 b70) b15 (neg2 b80) b154 b4 b26
  have b49 : v 49 := u15x1 (d21518 v h) (neg2 b42) b182 b218 b254 b82 b101 b118 (neg2 b24) (neg2 b80) b79 b41 (neg2 b2) b4 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b89 : ¬ v 89 := u5x1 h.g20.c2684 b52 b78 b79 b56
  have b53 : v 53 := u5x1 h.g20.c2711 b52 b78 b79 b56
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b29 : ¬ v 29 := u4x1 h.g6.c564 (neg2 b25) (neg2 b49) (neg2 b53)
  have b91 : ¬ v 91 := u7x0 (d21511 v h) (neg2 b45) (neg2 b42) (neg2 b120) (neg2 b7) (neg2 b24) (neg2 b2)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b208 : ¬ v 208 := u4x1 (d17240 v h) b90 b207 b206
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  have b270 : v 270 := u5x4 (d17383 v h) b26 (neg2 b122) b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b172 : ¬ v 172 := u3x1 h.g45.c6508 (neg2 b270) b29
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  exact u6x6 (d17081 v h) (neg2 b244) b29 b371 b369 (neg2 b80) b370

theorem d21524 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 116 ∨ ¬ v 156 ∨ v 101 ∨ ¬ v 70 ∨ ¬ v 24 ∨ v 79 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b64 : ¬ v 64 := u3x2 (d20394 v h) (neg2 b24) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  exact u5x5 h.g21.c2982 b60 b77 b78 b79 b64

theorem d21525 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 351 ∨ v 352 ∨ v 132 ∨ ¬ v 156 ∨ v 165 ∨ v 167 ∨ ¬ v 7 ∨ v 32 ∨ ¬ v 24 ∨ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b56 : ¬ v 56 := u3x1 (d20401 v h) (neg2 b50) (neg2 b24)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b240 : ¬ v 240 := u5x0 (d17052 v h) b52 (neg2 b91) b351 b352
  have b166 : ¬ v 166 := u3x0 h.g26.c3546 (neg2 b91) b52
  have b168 : v 168 := u5x2 h.g44.c6322 b32 b132 b56 b240
  exact u5x5 (d17176 v h) b85 (neg2 b168) b167 b165 b166

theorem d21526 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 324 ∨ v 352 ∨ v 184 ∨ v 132 ∨ ¬ v 116 ∨ ¬ v 156 ∨ v 165 ∨ v 101 ∨ v 218 ∨ v 167 ∨ ¬ v 7 ∨ v 32 ∨ ¬ v 24 ∨ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b91 : ¬ v 91 := u12x0 (d21525 v h) b351 b352 b132 (neg2 b156) b165 b167 (neg2 b7) b32 (neg2 b24) b85 (neg2 b2)
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b56 : ¬ v 56 := u3x1 (d20401 v h) (neg2 b50) (neg2 b24)
  exact u5x5 (d17003 v h) (neg2 b256) b56 (neg2 b90) b324 b323

theorem d21527 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 101 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 8 ∨ v 190 ∨ v 226 ∨ v 81 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b42 : ¬ v 42 := u11x0 (d21523 v h) (neg2 b8) b118 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b130 : ¬ v 130 := u2x0 h.g24.c3308 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b184 : ¬ v 184 := u5x2 h.g44.c6163 b16 b122 b194 b230
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b77 : v 77 := u10x0 (d21524 v h) (neg2 b116) (neg2 b156) b101 (neg2 b70) (neg2 b24) b79 (neg2 b2) (neg2 b3) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b49 : v 49 := u16x0 (d21526 v h) b324 b352 b184 b132 (neg2 b116) (neg2 b156) b165 b101 b218 b167 (neg2 b7) b32 (neg2 b24) b85 (neg2 b2)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b89 : ¬ v 89 := u5x1 h.g19.c2540 b50 b54 b71 b56
  have b240 : v 240 := u5x4 h.g36.c4597 b26 b34 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b92 : ¬ v 92 := u5x3 (d17101 v h) (neg2 b240) b52 b380 b379
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d21528 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 69 ∨ v 81 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b8 : v 8 := u5x0 h.g11.c1221 (neg2 b69) b78 b79 b16
  have b42 : ¬ v 42 := u11x0 (d21523 v h) (neg2 b8) b118 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) (neg2 b3) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b158 : ¬ v 158 := u16x0 (d21527 v h) b101 (neg2 b70) b71 (neg2 b8) b190 b226 b81 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) (neg2 b3) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b256 : v 256 := u8x2 (d17392 v h) (neg2 b69) b148 b182 b218 b219 b183 b16
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b255 : v 255 := u5x4 (d17317 v h) b16 (neg2 b69) (neg2 b256) b254
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b77 : ¬ v 77 := u6x2 (d16932 v h) (neg2 b256) b32 b286 b285 b287
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  exact u7x7 (d19310 v h) (neg2 b57) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77

theorem d21529 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 111 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr z))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d21530 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : v 69 := u11x0 (d21522 v h) b33 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b71 : v 71 := u14x2 (d21528 v h) b101 (neg2 b70) (neg2 b69) b81 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b21 (neg2 b3) (neg2 b17)
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b256 : v 256 := u8x2 (d17392 v h) (neg2 b69) b148 b182 b218 b219 b183 b16
  exact u4x4 (d17313 v h) b15 (neg2 b256) b254 b255

theorem d21531 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 69 ∨ v 40 ∨ ¬ v 33 ∨ ¬ v 80 ∨ v 34 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b38 : v 38 := u5x2 h.g15.c1863 b34 b69 b71 b40
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d21532 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 226 ∨ v 190 ∨ v 40 ∨ ¬ v 70 ∨ v 16 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 154 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g44.c6208 b16 b40 b158 b194 b230

theorem d21533 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x4 h.g13.c1490 b20 b21 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u11x0 (d21530 v h) (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b21 b189 (neg2 b3) (neg2 b17)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b112 : v 112 := u5x4 (d17375 v h) b20 (neg2 b73) b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b77 : v 77 := u8x0 (d15611 v h) (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b71 : ¬ v 71 := u11x0 (d21532 v h) b226 b190 b40 (neg2 b70) b16 b229 b193 b157 b154 b4
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b69 : v 69 := u7x1 (d21531 v h) b71 b40 (neg2 b33) (neg2 b80) b34 b26
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b81 : v 81 := u14x4 (d21528 v h) b101 (neg2 b70) b71 (neg2 b69) (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b21 (neg2 b3) (neg2 b17)
  exact u5x5 h.g16.c1890 b34 (neg2 b81) b38 b71 b40

theorem d21534 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 77 ∨ v 47 ∨ v 89 ∨ v 250 ∨ v 214 ∨ ¬ v 70 ∨ v 341 ∨ v 31 ∨ ¬ v 79 ∨ v 154 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b252 : ¬ v 252 := u5x2 (d17306 v h) (neg2 b77) b31 b251 b250
  have b343 : ¬ v 343 := u2x0 h.g52.c7108 b216
  exact u5x5 (d17027 v h) b252 (neg2 b79) b341 b342 b343

theorem d21535 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 230 ∨ v 194 ∨ v 158 ∨ ¬ v 77 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b40 : v 40 := u5x1 h.g44.c6208 b16 b158 b194 b230
  have b32 : ¬ v 32 := u4x1 h.g6.c531 (neg2 b30) (neg2 b38) (neg2 b40)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b220 : ¬ v 220 := u5x2 (d15377 v h) b32 b218 (neg2 b77) (neg2 b79)
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21536 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 32 ∨ ¬ v 261 ∨ v 24 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b270 : ¬ v 270 := u3x0 h.g45.c6511 (neg2 b184) b32
  have b266 : ¬ v 266 := u3x0 h.g45.c6478 (neg2 b184) b24
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  exact u3x3 (d12734 v h) (neg2 b271) b266 (neg2 b261)

theorem d21537 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 45 ∨ ¬ v 42 ∨ v 68 ∨ v 101 ∨ ¬ v 23 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b61 : ¬ v 61 := u4x3 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b58)
  have b63 : ¬ v 63 := u3x2 (d20418 v h) (neg2 b58) (neg2 b23)
  exact u5x5 h.g20.c2806 b57 b61 (neg2 b94) b63 b68

theorem d21538 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 71 ∨ v 81 ∨ v 69 ∨ v 24 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 85 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b49 : ¬ v 49 := u6x0 (d21513 v h) b72 (neg2 b30) b71 b69 (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b45 : v 45 := u5x1 h.g18.c2390 b44 b78 b47 b80
  have b77 : v 77 := u5x1 h.g18.c2336 b44 b78 b47 b80
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b158 : ¬ v 158 := u13x0 (d21534 v h) (neg2 b77) b47 b89 b250 b214 (neg2 b70) b341 b31 (neg2 b79) b154 b4 b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b16 : v 16 := u10x0 (d21535 v h) b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b184 : ¬ v 184 := u5x0 (d21536 v h) b32 (neg2 b261) b24 b26
  have b94 : ¬ v 94 := u7x0 (d21537 v h) (neg2 b45) (neg2 b42) b68 b101 (neg2 b23) (neg2 b17)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b218 : v 218 := u5x1 (d15377 v h) b32 (neg2 b220) (neg2 b77) (neg2 b79)
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  exact u5x5 h.g20.c2715 b52 b53 b78 b55 b80

theorem d21539 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 219 ∨ v 122 ∨ ¬ v 88 ∨ ¬ v 46 ∨ v 42 ∨ v 89 ∨ ¬ v 30 ∨ ¬ v 70 ∨ v 14 ∨ v 80 ∨ ¬ v 79 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b230 : ¬ v 230 := u5x1 (d17096 v h) b42 (neg2 b88) b376 b377
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b32 : ¬ v 32 := u4x1 h.g6.c559 (neg2 b30) (neg2 b46) (neg2 b48)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b77 : ¬ v 77 := u5x0 (d17318 v h) b32 (neg2 b256) b254 b255
  have b93 : v 93 := u4x0 (d17312 v h) (neg2 b256) b254 b255
  have b8 : v 8 := u5x0 h.g11.c1200 b77 b78 b14 b16
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  exact u7x7 (d19307 v h) (neg2 b8) (neg2 b57) b80 b78 (neg2 b17) (neg2 b3) b77

theorem d21540 (v : Nat → Prop) (h : Inputs v) : v 220 ∨ v 148 ∨ v 32 ∨ v 184 ∨ v 151 ∨ v 122 ∨ v 194 ∨ ¬ v 88 ∨ v 342 ∨ ¬ v 46 ∨ v 86 ∨ v 42 ∨ v 49 ∨ ¬ v 38 ∨ v 214 ∨ v 14 ∨ v 13 ∨ ¬ v 79 ∨ v 376 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b220 : ¬ v 220 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b230 : ¬ v 230 := u5x1 (d17096 v h) b42 (neg2 b88) b376 b377
  have b343 : v 343 := u6x5 (d17032 v h) (neg2 b256) b32 (neg2 b79) b341 b342
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  have b39 : ¬ v 39 := u4x1 h.g7.c642 (neg2 b38) (neg2 b46) (neg2 b47)
  have b215 : v 215 := u4x3 (d17257 v h) b13 (neg2 b216) b214
  have b153 : v 153 := u4x3 (d19536 v h) b13 b39 b189
  have b92 : v 92 := u2x1 h.g30.c3855 (neg2 b215)
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  exact u3x3 h.g25.c3455 (neg2 b152) (neg2 b92) b49

theorem d21541 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 46 ∨ v 42 ∨ v 49 ∨ ¬ v 38 ∨ v 33 ∨ v 69 ∨ v 13 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b16 : v 16 := u15x0 (d21539 v h) b219 b122 (neg2 b88) (neg2 b46) b42 b89 (neg2 b30) (neg2 b70) b14 b80 (neg2 b79) b376 (neg2 b3) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b220 : v 220 := u20x0 (d21540 v h) b148 b32 b184 b151 b122 b194 (neg2 b88) b342 (neg2 b46) b86 b42 b49 (neg2 b38) b214 b14 b13 (neg2 b79) b376 b189
  have b218 : v 218 := u4x2 (d17264 v h) b89 (neg2 b220) b219
  have b343 : ¬ v 343 := u3x0 h.g52.c7115 (neg2 b220) b32
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b55 : v 55 := u5x1 (d17000 v h) (neg2 b252) (neg2 b90) b324 b323
  exact u3x3 (d20391 v h) (neg2 b50) (neg2 b23) (neg2 b55)

theorem d21542 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 33 ∨ v 69 ∨ v 24 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b49 : ¬ v 49 := u6x0 (d21513 v h) b72 (neg2 b30) b71 b69 (neg2 b17)
  have b42 : ¬ v 42 := u13x0 (d21538 v h) b71 b81 b69 b24 (neg2 b23) b80 (neg2 b79) b34 b85 (neg2 b2) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b158 : ¬ v 158 := u16x0 (d21541 v h) (neg2 b46) b42 b49 (neg2 b38) b33 b69 b13 (neg2 b23) b80 (neg2 b79) b34 b41 b189 (neg2 b3) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b251 : v 251 := u7x4 (d11145 v h) b13 b214 b178 b250 b215 b179
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b58 : v 58 := u3x2 h.g23.c3257 (neg2 b121) (neg2 b96)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21543 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ ¬ v 23 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d21544 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 158 ∨ v 89 ∨ v 250 ∨ v 214 ∨ ¬ v 70 ∨ v 31 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 154 ∨ ¬ v 2 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b77 : v 77 := u5x1 h.g18.c2336 b44 b78 b47 b80
  exact u13x13 (d21534 v h) (neg2 b158) (neg2 b77) b47 b89 b250 b214 (neg2 b70) b341 b31 (neg2 b79) b154 b4 b26

theorem d21545 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 210 ∨ v 138 ∨ v 33 ∨ v 69 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b49 : ¬ v 49 := u6x0 (d21543 v h) (neg2 b30) b72 b69 (neg2 b23) (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b42 : ¬ v 42 := u14x0 (d21544 v h) (neg2 b158) b89 b250 b214 (neg2 b70) b31 (neg2 b23) b80 (neg2 b79) b154 (neg2 b2) b4 b26
  have b46 : ¬ v 46 := u16x1 (d21541 v h) (neg2 b158) b42 b49 (neg2 b38) b33 b69 b13 (neg2 b23) b80 (neg2 b79) b34 b41 b189 (neg2 b3) (neg2 b17)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b248 : ¬ v 248 := u5x4 h.g41.c5523 b12 b122 b46 b194
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d21546 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 194 ∨ v 229 ∨ v 158 ∨ v 81 ∨ v 89 ∨ ¬ v 30 ∨ v 146 ∨ v 101 ∨ v 24 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 85 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b45 : v 45 := u5x1 h.g18.c2390 b44 b78 b47 b80
  have b77 : v 77 := u5x1 h.g18.c2336 b44 b78 b47 b80
  have b94 : ¬ v 94 := u7x0 (d21537 v h) (neg2 b45) (neg2 b42) b68 b101 (neg2 b23) (neg2 b17)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b16 : v 16 := u10x0 (d21535 v h) b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b184 : ¬ v 184 := u5x0 (d21536 v h) b32 (neg2 b261) b24 b26
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b218 : v 218 := u4x2 (d17264 v h) b89 (neg2 b220) b219
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  exact u5x5 h.g20.c2715 b52 b53 b78 b55 b80

theorem d21547 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 69 ∨ v 24 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b49 : ¬ v 49 := u6x0 (d21543 v h) (neg2 b30) b72 b69 (neg2 b23) (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u13x0 (d21542 v h) b33 b69 b24 (neg2 b23) b80 (neg2 b79) b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b158 : ¬ v 158 := u14x0 (d21545 v h) b210 b138 b33 b69 (neg2 b23) b80 (neg2 b79) b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b42 : ¬ v 42 := u17x0 (d21546 v h) b194 b229 b158 b81 b89 (neg2 b30) b146 b101 b24 (neg2 b23) b80 (neg2 b79) b85 (neg2 b2) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  exact u5x5 (d17013 v h) b180 (neg2 b71) b335 b336 b333

theorem d21548 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 24 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b33 : v 33 := u12x0 (d21547 v h) b69 b24 (neg2 b23) b80 (neg2 b79) b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d21549 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 180 ∨ v 143 ∨ ¬ v 88 ∨ v 250 ∨ v 214 ∨ v 142 ∨ v 31 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b77 : v 77 := u5x1 h.g18.c2336 b44 b78 b47 b80
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d21550 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 255 ∨ v 219 ∨ v 93 ∨ v 89 ∨ ¬ v 88 ∨ ¬ v 70 ∨ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b377 : v 377 := u4x3 (d17090 v h) b256 (neg2 b88) b376
  exact u2x2 h.g55.c7390 (neg2 b377) b220

theorem d21551 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 71 ∨ ¬ v 47 ∨ v 194 ∨ v 230 ∨ v 183 ∨ v 122 ∨ ¬ v 115 ∨ ¬ v 88 ∨ v 68 ∨ v 72 ∨ ¬ v 70 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 80 ∨ ¬ v 79 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b29 : v 29 := u5x1 h.g14.c1671 b26 b30 b71 b72
  have b77 : ¬ v 77 := u5x1 h.g14.c1647 b26 b30 (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u7x5 (d12514 v h) b78 (neg2 b3) (neg2 b17) (neg2 b83) b80 b77
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b57 : ¬ v 57 := u7x1 (d19307 v h) (neg2 b8) b80 b78 (neg2 b17) (neg2 b3) b77
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b16 : v 16 := u8x0 (d21550 v h) b255 b219 b93 b89 (neg2 b88) (neg2 b70) b376
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b52 : ¬ v 52 := u4x2 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g8.c724 (neg2 b45) (neg2 b47) (neg2 b53)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d21552 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 33 ∨ ¬ v 30 ∨ v 86 ∨ v 42 ∨ v 122 ∨ ¬ v 115 ∨ ¬ v 88 ∨ ¬ v 70 ∨ ¬ v 69 ∨ v 14 ∨ v 13 ∨ v 80 ∨ ¬ v 79 ∨ v 41 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b16 : v 16 := u15x0 (d21539 v h) b219 b122 (neg2 b88) (neg2 b46) b42 b89 (neg2 b30) (neg2 b70) b14 b80 (neg2 b79) b376 (neg2 b3) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b39 : ¬ v 39 := u4x1 h.g7.c640 (neg2 b37) (neg2 b45) (neg2 b47)
  have b55 : ¬ v 55 := u4x3 h.g8.c724 (neg2 b45) (neg2 b47) (neg2 b53)
  have b153 : v 153 := u4x3 (d19536 v h) b13 b39 b189
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b92 : ¬ v 92 := u3x1 h.g25.c3455 (neg2 b152) b49
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b216 : ¬ v 216 := u5x2 (d17260 v h) (neg2 b69) b14 b214 b215
  have b252 : ¬ v 252 := u5x0 (d17000 v h) b55 (neg2 b90) b324 b323
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d21553 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 30 ∨ v 71 ∨ v 352 ∨ ¬ v 157 ∨ ¬ v 158 ∨ v 101 ∨ v 72 ∨ ¬ v 8 ∨ v 351 ∨ v 34 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b240 : v 240 := u5x4 h.g36.c4597 b26 b34 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b89 : ¬ v 89 := u5x1 h.g19.c2538 b50 b54 b71 b72
  have b91 : ¬ v 91 := u5x2 (d17052 v h) (neg2 b240) b52 b351 b352
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d21554 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 42 ∨ ¬ v 158 ∨ v 101 ∨ ¬ v 70 ∨ ¬ v 69 ∨ v 13 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b30 : v 30 := u19x0 (d21551 v h) b71 (neg2 b47) b194 b230 b183 b122 (neg2 b115) (neg2 b88) b68 b72 (neg2 b70) (neg2 b8) (neg2 b7) b80 (neg2 b79) b376 (neg2 b3) (neg2 b17)
  have b49 : ¬ v 49 := u13x0 (d21553 v h) (neg2 b30) b71 b352 (neg2 b157) (neg2 b158) b101 b72 (neg2 b8) b351 b34 (neg2 b3) (neg2 b17)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b33 : v 33 := u18x1 (d21552 v h) b49 (neg2 b30) b86 b42 b122 (neg2 b115) (neg2 b88) (neg2 b70) (neg2 b69) b14 b13 b80 (neg2 b79) b41 b189 (neg2 b3) (neg2 b17)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b37 : v 37 := u5x1 h.g16.c1918 b34 b38 (neg2 b83) b72
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d21555 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 71 ∨ v 170 ∨ ¬ v 115 ∨ ¬ v 88 ∨ v 72 ∨ ¬ v 70 ∨ ¬ v 8 ∨ ¬ v 69 ∨ ¬ v 7 ∨ v 75 ∨ v 80 ∨ ¬ v 79 ∨ v 376 ∨ v 21 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b77 : ¬ v 77 := u5x1 h.g14.c1647 b26 b30 (neg2 b79) b72
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b57 : ¬ v 57 := u7x1 (d19307 v h) (neg2 b8) b80 b78 (neg2 b17) (neg2 b3) b77
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b16 : v 16 := u8x0 (d21550 v h) b255 b219 b93 b89 (neg2 b88) (neg2 b70) b376
  have b6 : v 6 := u5x0 h.g11.c1147 (neg2 b69) (neg2 b70) b75 b76
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c274 (neg2 b8) (neg2 b16) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b48 : v 48 := u4x2 (d19516 v h) b40 b15 b189
  have b43 : v 43 := u4x2 (d19534 v h) b5 b35 b189
  exact u4x4 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b43) (neg2 b48)

theorem d21556 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 71 ∨ v 86 ∨ v 42 ∨ v 122 ∨ ¬ v 115 ∨ ¬ v 88 ∨ ¬ v 70 ∨ ¬ v 69 ∨ v 13 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 41 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b30 : v 30 := u18x0 (d21555 v h) (neg2 b71) b170 (neg2 b115) (neg2 b88) b72 (neg2 b70) (neg2 b8) (neg2 b69) (neg2 b7) b75 b80 (neg2 b79) b376 b21 b189 (neg2 b3) (neg2 b17)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b33 : v 33 := u18x1 (d21552 v h) b49 (neg2 b30) b86 b42 b122 (neg2 b115) (neg2 b88) (neg2 b70) (neg2 b69) b14 b13 b80 (neg2 b79) b41 b189 (neg2 b3) (neg2 b17)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b37 : v 37 := u5x1 h.g16.c1918 b34 b38 (neg2 b83) b72
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d21557 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 101 ∨ ¬ v 70 ∨ ¬ v 69 ∨ v 80 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u8x0 (d21533 v h) b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b42 : ¬ v 42 := u11x0 (d21549 v h) b180 b143 (neg2 b88) b250 b214 b142 b31 (neg2 b23) b80 (neg2 b2)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b71 : v 71 := u15x0 (d21554 v h) b42 (neg2 b158) b101 (neg2 b70) (neg2 b69) b13 b80 (neg2 b79) b34 b41 b21 b189 b20 (neg2 b17)
  have b30 : v 30 := u18x0 (d21555 v h) (neg2 b71) b170 (neg2 b115) (neg2 b88) b72 (neg2 b70) (neg2 b8) (neg2 b69) (neg2 b7) b75 b80 (neg2 b79) b376 b21 b189 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u18x0 (d21556 v h) (neg2 b71) b86 b42 b122 (neg2 b115) (neg2 b88) (neg2 b70) (neg2 b69) b13 b80 (neg2 b79) b34 b41 b21 b189 b20 (neg2 b17)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b240 : v 240 := u5x4 h.g36.c4597 b26 b34 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b89 : ¬ v 89 := u5x1 h.g19.c2544 b50 b54 b55 b72
  have b91 : ¬ v 91 := u5x2 (d17052 v h) (neg2 b240) b52 b351 b352
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d21558 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 81 ∨ v 194 ∨ v 229 ∨ v 158 ∨ v 146 ∨ v 101 ∨ v 72 ∨ v 24 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 79 ∨ v 85 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b77 : v 77 := u5x1 h.g18.c2336 b44 b78 b47 b80
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b89 : v 89 := u17x5 (d21546 v h) (neg2 b42) b194 b229 b158 b81 (neg2 b30) b146 b101 b24 (neg2 b23) b80 (neg2 b79) b85 (neg2 b2) (neg2 b3) (neg2 b17)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  exact u5x5 h.g19.c2544 b50 (neg2 b89) b54 b55 b72

theorem d21559 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 70 ∨ v 24 ∨ v 80 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b79 : v 79 := u8x0 (d21533 v h) b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b69 : v 69 := u11x0 (d21548 v h) b24 (neg2 b23) b80 (neg2 b79) b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b158 : ¬ v 158 := u12x0 (d21557 v h) b101 (neg2 b70) (neg2 b69) b80 b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b42 : ¬ v 42 := u16x0 (d21558 v h) b81 b194 b229 b158 b146 b101 b72 b24 (neg2 b23) b80 (neg2 b79) b85 (neg2 b2) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b92 : ¬ v 92 := u4x0 (d20897 v h) (neg2 b121) (neg2 b116) (neg2 b17)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b216 : ¬ v 216 := u3x1 h.g46.c6518 (neg2 b271) b31
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b251 : v 251 := u7x4 (d11145 v h) b13 b214 b178 b250 b215 b179
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b77 : ¬ v 77 := u6x2 (d16930 v h) (neg2 b252) b31 b286 b285 b287
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  exact u7x7 (d19307 v h) (neg2 b8) (neg2 b57) b80 b78 (neg2 b17) (neg2 b3) b77

theorem d21560 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ v 22 ∨ ¬ v 11 ∨ v 233 ∨ v 197 ∨ v 196 ∨ v 5 ∨ v 93 ∨ ¬ v 7 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b46 : v 46 := u8x1 (d18181 v h) (neg2 b88) b43 b22 b5 b233 b197 b196
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d21561 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 24 ∨ v 80 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b79 : v 79 := u8x0 (d21533 v h) b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b69 : v 69 := u11x0 (d21548 v h) b24 (neg2 b23) b80 (neg2 b79) b34 b41 (neg2 b2) b189 (neg2 b3) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : v 101 := u11x0 (d21559 v h) (neg2 b70) b24 b80 b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b57 : ¬ v 57 := u7x1 (d19307 v h) (neg2 b8) b80 b78 (neg2 b17) (neg2 b3) b77
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b76 : ¬ v 76 := u5x3 (d17743 v h) b19 b5 b27 (neg2 b79)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b35 : v 35 := u11x5 (d18188 v h) b5 (neg2 b79) b41 b57 b27 b196 b160 b19 (neg2 b106) b189
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b43 : ¬ v 43 := u8x0 (d12472 v h) (neg2 b8) (neg2 b39) (neg2 b35) (neg2 b6) b78 b80 b77
  have b88 : ¬ v 88 := u11x0 (d21560 v h) b43 b22 (neg2 b11) b233 b197 b196 b5 b93 (neg2 b7) b20
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d21562 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 77 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d21570 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 77 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b63 : ¬ v 63 := u3x2 (d20418 v h) (neg2 b58) (neg2 b23)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d21571 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 77 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d21572 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 23 ∨ v 80 ∨ v 34 ∨ ¬ v 2 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u5x0 (d21562 v h) b77 (neg2 b23) b80 (neg2 b2)
  have b58 : ¬ v 58 := u5x0 (d21570 v h) b77 (neg2 b23) b80 (neg2 b2)
  have b50 : ¬ v 50 := u5x0 (d21571 v h) b77 (neg2 b23) b80 (neg2 b2)
  exact u5x5 h.g36.c4608 b26 b34 b42 b50 b58

theorem d21573 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b79 : v 79 := u8x0 (d21533 v h) b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b77 : v 77 := u6x0 (d21572 v h) (neg2 b23) b80 b34 (neg2 b2) b26
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b24 : v 24 := u10x1 (d21561 v h) (neg2 b70) b80 b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d21574 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 154 ∨ v 4 ∨ ¬ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b118 : v 118 := u7x3 (d15391 v h) b4 (neg2 b80) (neg2 b70) (neg2 b79) b26 b154
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b226 : ¬ v 226 := u3x0 h.g31.c3927 (neg2 b81) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3695 (neg2 b81) b34
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d21575 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 15 ∨ v 274 ∨ v 370 ∨ ¬ v 74 ∨ v 81 ∨ v 89 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 85 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b244 : ¬ v 244 := u6x0 (d16976 v h) b21 b310 (neg2 b74) b311 b309
  have b371 : v 371 := u6x2 (d17080 v h) (neg2 b248) b30 b369 (neg2 b80) b370
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  exact u3x3 h.g46.c6552 (neg2 b275) (neg2 b220) b15

theorem d21576 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 124 ∨ ¬ v 74 ∨ v 81 ∨ v 89 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b163 : ¬ v 163 := u6x1 (d20767 v h) b27 b160 (neg2 b79) (neg2 b80) b85
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d21577 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 6 ∨ v 274 ∨ v 370 ∨ ¬ v 74 ∨ v 75 ∨ v 81 ∨ v 89 ∨ ¬ v 69 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 85 ∨ ¬ v 2 ∨ v 21 ∨ ¬ v 3 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b24 : v 24 := u5x4 h.g13.c1498 b20 b21 b78 b23
  have b76 : ¬ v 76 := u5x4 h.g13.c1497 b20 b21 b78 b23
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : v 30 := u11x0 (d21575 v h) b15 b274 b370 (neg2 b74) b81 b89 (neg2 b80) (neg2 b79) b85 b21
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d21578 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 13 ∨ v 274 ∨ v 342 ∨ ¬ v 74 ∨ v 81 ∨ v 89 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 85 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b244 : ¬ v 244 := u6x0 (d16976 v h) b21 b310 (neg2 b74) b311 b309
  have b343 : v 343 := u6x5 (d17030 v h) (neg2 b248) b30 (neg2 b79) b341 b342
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  exact u3x3 h.g46.c6551 (neg2 b275) (neg2 b216) b13

theorem d21579 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 369 ∨ v 365 ∨ v 183 ∨ v 219 ∨ ¬ v 76 ∨ v 180 ∨ v 31 ∨ v 13 ∨ v 274 ∨ v 370 ∨ ¬ v 74 ∨ v 89 ∨ ¬ v 80 ∨ v 85 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b252 : ¬ v 252 := u6x0 (d17077 v h) b31 b371 b369 (neg2 b80) b370
  have b244 : ¬ v 244 := u6x0 (d17073 v h) b21 b367 b365 (neg2 b76) b366
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  exact u3x3 h.g46.c6551 (neg2 b275) (neg2 b216) b13

theorem d21580 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 85 ∨ ¬ v 2 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : ¬ v 70 := u8x0 (d21574 v h) (neg2 b80) (neg2 b79) b34 b154 b4 (neg2 b3) b26
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u5x1 h.g14.c1603 b26 b70 (neg2 b79) (neg2 b80)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b82 : ¬ v 82 := u6x0 (d16888 v h) b34 b157 b156 (neg2 b158) b154
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b6 : ¬ v 6 := u10x0 (d21576 v h) b124 (neg2 b74) b81 b89 (neg2 b80) (neg2 b79) b85 (neg2 b3) (neg2 b17)
  have b23 : v 23 := u16x0 (d21577 v h) b6 b274 b370 (neg2 b74) b75 b81 b89 (neg2 b69) (neg2 b80) (neg2 b79) b85 (neg2 b2) b21 (neg2 b3) b20
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b30 : v 30 := u11x0 (d21578 v h) b13 b274 b342 (neg2 b74) b81 b89 (neg2 b80) (neg2 b79) b85 b21
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b76 : v 76 := u5x4 h.g11.c1156 b6 (neg2 b69) b12 b75
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b24 : v 24 := u16x0 (d21579 v h) b369 b365 b183 b219 (neg2 b76) b180 b31 b13 b274 b370 (neg2 b74) b89 (neg2 b80) b85 b21
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d21581 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u8x0 (d21533 v h) b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b80 : v 80 := u8x0 (d21573 v h) b34 b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b70 : ¬ v 70 := u8x0 (d21574 v h) (neg2 b80) (neg2 b79) b34 b154 b4 (neg2 b3) b26
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u5x1 h.g14.c1603 b26 b70 (neg2 b79) (neg2 b80)
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b158 : ¬ v 158 := u9x0 (d21580 v h) (neg2 b80) (neg2 b79) b34 b85 (neg2 b2) b21 b20 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b28 : ¬ v 28 := u6x0 (d21229 v h) b230 b194 (neg2 b29) b158 (neg2 b3)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  exact u4x4 (d17377 v h) b132 b271 b272 b270

theorem d21582 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 49 ∨ v 84 ∨ v 68 ∨ v 86 ∨ v 101 ∨ ¬ v 37 ∨ ¬ v 153 ∨ v 33 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b92 : ¬ v 92 := u3x1 h.g25.c3455 (neg2 b152) b49
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b53 : v 53 := u5x1 h.g19.c2475 b49 (neg2 b90) b67 b68
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d21583 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 194 ∨ v 230 ∨ v 122 ∨ ¬ v 30 ∨ ¬ v 77 ∨ v 107 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : v 27 := u4x3 (d17357 v h) b106 b107 (neg2 b77)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u8x4 (d18492 v h) (neg2 b30) b230 b194 b122 (neg2 b27) (neg2 b25) (neg2 b3)
  exact u5x5 h.g37.c4763 b6 b35 b43 b194 b230

theorem d21584 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 27 ∨ v 19 ∨ v 129 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 46 ∨ v 194 ∨ v 230 ∨ ¬ v 88 ∨ v 122 ∨ v 131 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 77 ∨ ¬ v 7 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 34 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b201 : ¬ v 201 := u3x0 h.g29.c3769 (neg2 b82) b36
  have b237 : ¬ v 237 := u3x0 h.g31.c4001 (neg2 b82) b36
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b76 : ¬ v 76 := u5x3 (d17743 v h) b19 b5 b27 (neg2 b79)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b28 : ¬ v 28 := u4x2 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b30)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  exact u11x11 (d20232 v h) b28 (neg2 b77) b131 b239 b203 b237 b129 b201 (neg2 b79) b27 b43

theorem d21585 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b34 : v 34 := u7x0 (d21581 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b153 : v 153 := u6x4 (d21382 v h) (neg2 b34) (neg2 b2) b21 b189 b20
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b47 : v 47 := u4x2 (d19581 v h) b13 b39 b189
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b42 : ¬ v 42 := u3x0 (d20388 v h) (neg2 b47) (neg2 b23)
  have b77 : v 77 := u5x1 h.g16.c2011 b36 b78 b39 b80
  have b37 : v 37 := u5x1 h.g17.c2065 b36 b78 b39 b80
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b106 : v 106 := u10x0 (d21583 v h) b194 b230 b122 (neg2 b30) (neg2 b77) b107 (neg2 b34) (neg2 b2) (neg2 b3)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b82 : ¬ v 82 := u20x0 (d21584 v h) b27 b19 b129 (neg2 b6) (neg2 b106) (neg2 b46) b194 b230 (neg2 b88) b122 b131 (neg2 b30) (neg2 b37) (neg2 b77) (neg2 b7) b75 (neg2 b79) (neg2 b34) (neg2 b2)
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b49 : v 49 := u10x1 (d21582 v h) b82 b84 b68 b86 b101 (neg2 b37) (neg2 b153) b33 (neg2 b34)
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b69 : v 69 := u6x3 (d21543 v h) (neg2 b49) (neg2 b30) b72 (neg2 b23) (neg2 b17)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b76 : v 76 := u5x4 h.g19.c2592 b51 b73 b54 b75
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u5x5 (d17743 v h) b19 b5 b27 (neg2 b76) (neg2 b79)

theorem d21586 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 49 ∨ ¬ v 156 ∨ v 86 ∨ ¬ v 37 ∨ v 67 ∨ v 101 ∨ ¬ v 153 ∨ ¬ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b91 : ¬ v 91 := u4x0 (d21508 v h) (neg2 b151) (neg2 b156) (neg2 b17)
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b53 : v 53 := u5x1 h.g19.c2475 b49 (neg2 b90) b67 b68
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d21587 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 115 ∨ ¬ v 156 ∨ v 86 ∨ ¬ v 37 ∨ v 380 ∨ v 67 ∨ v 254 ∨ v 15 ∨ v 101 ∨ ¬ v 24 ∨ ¬ v 153 ∨ ¬ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b116 : ¬ v 116 := u10x0 (d21586 v h) b49 (neg2 b156) b86 (neg2 b37) b67 b101 (neg2 b153) (neg2 b34) (neg2 b17)
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b58 : ¬ v 58 := u7x0 (d21444 v h) b67 (neg2 b37) (neg2 b24) (neg2 b34) b66 (neg2 b17)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b92 : ¬ v 92 := u4x2 (d17097 v h) b256 b380 b379
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b68 : ¬ v 68 := u5x4 (d14370 v h) b49 (neg2 b91) (neg2 b153) b33
  have b53 : v 53 := u5x1 h.g19.c2469 b49 b66 (neg2 b91) b68
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d21588 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 285 ∨ v 86 ∨ ¬ v 37 ∨ ¬ v 77 ∨ v 380 ∨ v 15 ∨ v 101 ∨ ¬ v 24 ∨ ¬ v 80 ∨ ¬ v 153 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b71 : ¬ v 71 := u11x0 (d21532 v h) b226 b190 b40 (neg2 b70) b16 b229 b193 b157 b154 b4
  have b30 : v 30 := u5x2 h.g14.c1646 b26 (neg2 b77) b71 b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b49 : v 49 := u14x0 (d21587 v h) b115 (neg2 b156) b86 (neg2 b37) b380 b67 b254 b15 b101 (neg2 b24) (neg2 b153) (neg2 b34) (neg2 b17)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b89 : ¬ v 89 := u5x1 h.g19.c2540 b50 b54 b71 b56
  have b53 : v 53 := u5x1 h.g19.c2567 b50 b54 b71 b56
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b29 : ¬ v 29 := u4x1 h.g6.c564 (neg2 b25) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b287 : v 287 := u6x5 (d16932 v h) (neg2 b256) b32 (neg2 b77) b286 b285
  exact u2x2 h.g47.c6644 (neg2 b287) b208

theorem d21589 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u7x0 (d21585 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b34 : v 34 := u7x0 (d21581 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b153 : v 153 := u6x4 (d21382 v h) (neg2 b34) (neg2 b2) b21 b189 b20
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b48 : v 48 := u4x2 (d19516 v h) b40 b15 b189
  have b184 : ¬ v 184 := u4x3 (d19522 v h) b15 b40 b189
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b42 : ¬ v 42 := u3x1 (d20387 v h) (neg2 b48) (neg2 b24)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b77 : v 77 := u5x1 h.g16.c2007 b36 b78 b79 b40
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b158 : ¬ v 158 := u15x0 (d21588 v h) b285 b86 (neg2 b37) (neg2 b77) b380 b15 b101 (neg2 b24) (neg2 b80) (neg2 b153) (neg2 b34) b41 (neg2 b3) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b220 : ¬ v 220 := u5x2 (d17271 v h) (neg2 b77) b32 b218 b219
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  have b377 : v 377 := u4x3 (d17090 v h) b256 (neg2 b88) b376
  exact u2x2 h.g55.c7390 (neg2 b377) b220

theorem d21590 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 342 ∨ v 370 ∨ ¬ v 74 ∨ v 89 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 274 ∨ v 81 ∨ v 85 ∨ ¬ v 2 ∨ v 21 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b15 : v 15 := u11x1 (d21575 v h) b30 b274 b370 (neg2 b74) b81 b89 (neg2 b80) (neg2 b79) b85 b21
  have b13 : v 13 := u11x1 (d21578 v h) b30 b274 b342 (neg2 b74) b81 b89 (neg2 b80) (neg2 b79) b85 b21
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u5x5 h.g13.c1498 b20 b21 b78 b23 b24

theorem d21591 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 81 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : v 124 := u10x1 (d21576 v h) (neg2 b6) (neg2 b74) b81 b89 (neg2 b80) (neg2 b79) b85 (neg2 b3) (neg2 b17)
  exact u3x3 h.g23.c3270 (neg2 b124) (neg2 b74) b19

theorem d21592 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b34 : v 34 := u7x0 (d21581 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b80 : v 80 := u7x0 (d21585 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b79 : v 79 := u7x0 (d21589 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u5x1 h.g14.c1603 b26 b70 (neg2 b79) (neg2 b80)
  have b153 : v 153 := u6x4 (d21382 v h) (neg2 b34) (neg2 b2) b21 b189 b20
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b30 : v 30 := u13x0 (d21590 v h) b342 b370 (neg2 b74) b89 (neg2 b79) (neg2 b80) b274 b81 b85 (neg2 b2) b21 b20
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b23 : v 23 := u16x0 (d21577 v h) b6 b274 b370 (neg2 b74) b75 b81 b89 (neg2 b69) (neg2 b80) (neg2 b79) b85 (neg2 b2) b21 (neg2 b3) b20
  have b76 : v 76 := u5x4 h.g11.c1156 b6 (neg2 b69) b12 b75
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b180 : ¬ v 180 := u4x0 (d19594 v h) b13 b189 b39
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  exact u16x16 (d21579 v h) b24 b369 b365 b183 b219 (neg2 b76) b180 b31 b13 b274 b370 (neg2 b74) b89 (neg2 b80) b85 b21

theorem d21593 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b34 : v 34 := u7x0 (d21581 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : v 80 := u7x0 (d21585 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b79 : v 79 := u7x0 (d21589 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b158 : ¬ v 158 := u7x0 (d21592 v h) b41 (neg2 b2) b21 b189 b20 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u3x2 (d20380 v h) (neg2 b35) (neg2 b34)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b27 : v 27 := u5x3 (d18143 v h) (neg2 b80) (neg2 b79) b5 b19
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b230 : v 230 := u5x4 h.g40.c5233 b10 b37 b158 b194
  have b61 : v 61 := u5x4 h.g40.c5235 b10 b37 b158 b194
  have b94 : v 94 := u5x0 (d16901 v h) b226 (neg2 b230) b228 b229
  have b59 : ¬ v 59 := u4x2 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b61)
  exact u3x3 h.g22.c3142 (neg2 b106) (neg2 b94) b59

theorem d21594 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u6x3 (d20924 v h) (neg2 b3) b78 (neg2 b41) b80 (neg2 b17)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b69 : v 69 := u7x5 (d21487 v h) b72 b47 b42 (neg2 b41) (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b45 : v 45 := u8x1 (d20472 v h) b47 b72 (neg2 b41) (neg2 b77) b31 (neg2 b25) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b85 : ¬ v 85 := u5x1 h.g17.c2219 b42 b46 b47 b72
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b73 : v 73 := u7x4 (d18121 v h) (neg2 b25) (neg2 b41) b75 (neg2 b6) b76 (neg2 b3)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g15.c1737 b27 b29 (neg2 b79) b76
  have b111 : v 111 := u5x3 (d17375 v h) b20 (neg2 b73) b110 b112
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b88 : ¬ v 88 := u8x0 (d18181 v h) b46 b43 b22 b5 b233 b197 b196
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d21595 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u6x0 (d21594 v h) (neg2 b41) (neg2 b2) b21 b20 (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u6x5 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b78
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b158 : ¬ v 158 := u10x0 (d21516 v h) b48 b218 b254 (neg2 b70) b15 (neg2 b80) b154 b4 b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b30 : v 30 := u5x2 h.g14.c1646 b26 (neg2 b77) b71 b32
  have b69 : v 69 := u7x5 (d21483 v h) b71 b48 b42 (neg2 b41) (neg2 b80) b26
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b8 : v 8 := u5x0 h.g11.c1221 (neg2 b69) b78 b79 b16
  have b85 : ¬ v 85 := u5x1 h.g17.c2215 b42 b46 b71 b48
  have b45 : v 45 := u5x1 h.g18.c2242 b42 b46 b71 b48
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b112 : ¬ v 112 := u3x0 h.g23.c3189 (neg2 b88) b44
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b75 : ¬ v 75 := u9x1 (d19222 v h) (neg2 b45) b207 b243 (neg2 b41) b274 (neg2 b17) (neg2 b3) (neg2 b70)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  exact u8x8 (d16753 v h) (neg2 b41) (neg2 b88) b75 (neg2 b30) (neg2 b25) (neg2 b6) b73 (neg2 b3)

theorem d21596 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 42 ∨ ¬ v 41 ∨ v 4 ∨ ¬ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b101 : ¬ v 101 := u3x0 h.g22.c3099 (neg2 b85) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b69 : ¬ v 69 := u7x1 (d16747 v h) b4 b26 (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21597 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 85 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 42 ∨ ¬ v 2 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b158 : ¬ v 158 := u9x0 (d21580 v h) (neg2 b80) (neg2 b79) b34 b85 (neg2 b2) b21 b20 (neg2 b17)
  have b70 : ¬ v 70 := u8x0 (d21574 v h) (neg2 b80) (neg2 b79) b34 b154 b4 (neg2 b3) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u5x1 h.g14.c1603 b26 b70 (neg2 b79) (neg2 b80)
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b86 : ¬ v 86 := u6x1 (d16882 v h) b42 (neg2 b122) b121 b120 b118
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : ¬ v 163 := u6x1 (d20767 v h) b27 b160 (neg2 b79) (neg2 b80) b85
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d21598 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 45 ∨ v 10 ∨ v 190 ∨ v 226 ∨ v 118 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 229 ∨ v 193 ∨ v 121 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u6x2 (d16882 v h) b42 (neg2 b86) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16904 v h) b42 (neg2 b86) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16897 v h) b42 (neg2 b86) b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d21599 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b41 : v 41 := u6x0 (d21593 v h) (neg2 b2) b21 b189 b20 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b80 : v 80 := u6x0 (d21594 v h) (neg2 b41) (neg2 b2) b21 b20 (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b79 : v 79 := u6x0 (d21595 v h) (neg2 b41) (neg2 b2) b21 b20 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b85 : ¬ v 85 := u8x0 (d21596 v h) (neg2 b79) (neg2 b80) b42 (neg2 b41) b4 (neg2 b3) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b34 : v 34 := u9x0 (d21597 v h) b85 (neg2 b79) (neg2 b80) b42 (neg2 b2) b21 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u5x1 h.g14.c1603 b26 b70 (neg2 b79) (neg2 b80)
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u13x0 (d21598 v h) b45 b10 b190 b226 b118 b192 b120 b228 b229 b193 b121 b42
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b27 : v 27 := u6x0 (d20767 v h) (neg2 b163) b160 (neg2 b79) (neg2 b80) b85
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b230 : v 230 := u8x2 (d17983 v h) (neg2 b29) b194 b45 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b3)
  have b61 : v 61 := u5x4 h.g40.c5235 b10 b37 b158 b194
  have b94 : v 94 := u5x0 (d16901 v h) b226 (neg2 b230) b228 b229
  have b59 : ¬ v 59 := u4x2 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b61)
  exact u3x3 h.g22.c3142 (neg2 b106) (neg2 b94) b59

theorem d21600 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 37 ∨ v 68 ∨ ¬ v 23 ∨ v 41 ∨ ¬ v 34 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  exact u5x5 h.g17.c2147 b41 b45 b66 b47 b68

theorem d21601 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 30 ∨ v 69 ∨ v 72 ∨ ¬ v 23 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b58 : ¬ v 58 := u3x0 (d20381 v h) (neg2 b57) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  exact u5x5 h.g20.c2842 b58 b69 b62 b63 b72

theorem d21602 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 27 ∨ v 19 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 93 ∨ v 22 ∨ v 194 ∨ v 230 ∨ ¬ v 37 ∨ ¬ v 88 ∨ v 14 ∨ v 75 ∨ ¬ v 79 ∨ v 80 ∨ v 2 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b8 : v 8 := u5x0 h.g12.c1261 b10 (neg2 b70) b14 b80
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b76 : ¬ v 76 := u5x3 (d17743 v h) b19 b5 b27 (neg2 b79)
  have b11 : ¬ v 11 := u11x3 (d21560 v h) (neg2 b88) b43 b22 b233 b197 b196 b5 b93 (neg2 b7) b20
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d21604 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 46 ∨ v 49 ∨ v 69 ∨ ¬ v 47 ∨ ¬ v 37 ∨ v 68 ∨ ¬ v 88 ∨ v 72 ∨ v 41 ∨ ¬ v 34 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g8.c724 (neg2 b45) (neg2 b47) (neg2 b53)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d21605 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 112 ∨ v 41 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b42 : ¬ v 42 := u7x0 (d21600 v h) (neg2 b37) b68 (neg2 b23) b41 (neg2 b34) b66
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b47 : v 47 := u5x2 h.g43.c5901 b14 b39 b194 b230
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b49 : ¬ v 49 := u6x0 (d21543 v h) (neg2 b30) b72 b69 (neg2 b23) (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b57 : ¬ v 57 := u6x0 (d21601 v h) (neg2 b30) b69 b72 (neg2 b23) (neg2 b17)
  have b67 : v 67 := u12x0 (d21604 v h) (neg2 b46) b49 b69 (neg2 b47) (neg2 b37) b68 (neg2 b88) b72 b41 (neg2 b34) b66
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b8 : v 8 := u5x0 h.g38.c4953 b122 b44 b194 b230
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d21607 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 131 ∨ v 239 ∨ v 203 ∨ v 10 ∨ v 57 ∨ v 49 ∨ v 130 ∨ v 166 ∨ v 238 ∨ v 202 ∨ ¬ v 8 ∨ v 165 ∨ v 116 ∨ v 39 ∨ v 31 ∨ v 75 ∨ v 41 ∨ v 81 ∨ ¬ v 158 ∨ ¬ v 70 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b168 : v 168 := u5x2 h.g44.c6045 b31 b39 b204 b240
  have b132 : v 132 := u6x4 (d20434 v h) (neg2 b158) b204 (neg2 b17) b41 b240
  have b167 : v 167 := u5x2 (d17176 v h) b85 (neg2 b168) b165 b166
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b129 : v 129 := u5x3 (d17120 v h) b81 b131 b130 (neg2 b132)
  have b76 : ¬ v 76 := u3x1 h.g26.c3551 (neg2 b167) b20
  have b74 : ¬ v 74 := u3x1 h.g24.c3303 (neg2 b129) b20
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u3x3 (d17352 v h) b5 b106 b107

theorem d21608 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 8 ∨ ¬ v 47 ∨ v 194 ∨ v 230 ∨ v 165 ∨ ¬ v 37 ∨ v 68 ∨ ¬ v 88 ∨ v 72 ∨ v 39 ∨ v 31 ∨ v 75 ∨ ¬ v 79 ∨ v 80 ∨ v 41 ∨ v 81 ∨ ¬ v 70 ∨ v 66 ∨ v 122 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b77 : ¬ v 77 := u5x1 h.g14.c1647 b26 b30 (neg2 b79) b72
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b49 : ¬ v 49 := u7x0 (d19306 v h) b80 b78 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b57 : ¬ v 57 := u7x1 (d19307 v h) (neg2 b8) b80 b78 (neg2 b17) (neg2 b3) b77
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b115 : v 115 := u23x0 (d21607 v h) b131 b239 b203 b10 b57 b49 b130 b166 b238 b202 (neg2 b8) b165 b116 b39 b31 b75 b41 b81 (neg2 b158) (neg2 b70) b20 (neg2 b17)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b55 : ¬ v 55 := u4x3 h.g8.c724 (neg2 b45) (neg2 b47) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b53)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d21609 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 115 ∨ v 49 ∨ v 130 ∨ v 166 ∨ v 238 ∨ v 202 ∨ ¬ v 8 ∨ v 194 ∨ v 230 ∨ v 165 ∨ ¬ v 37 ∨ ¬ v 88 ∨ v 39 ∨ v 31 ∨ v 75 ∨ v 80 ∨ v 41 ∨ v 81 ∨ ¬ v 70 ∨ v 122 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b57 : ¬ v 57 := u7x1 (d19307 v h) (neg2 b8) b80 b78 (neg2 b17) (neg2 b3) b77
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  exact u23x23 (d21607 v h) b115 b131 b239 b203 b10 b57 b49 b130 b166 b238 b202 (neg2 b8) b165 b116 b39 b31 b75 b41 b81 (neg2 b158) (neg2 b70) b20 (neg2 b17)

theorem d21610 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 206 ∨ v 90 ∨ v 49 ∨ v 12 ∨ v 194 ∨ v 230 ∨ v 86 ∨ ¬ v 88 ∨ v 72 ∨ v 39 ∨ v 14 ∨ v 41 ∨ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : ¬ v 87 := u5x3 h.g17.c2145 b41 b45 b66 (neg2 b88)
  have b67 : v 67 := u5x3 h.g17.c2142 b41 b45 b66 (neg2 b88)
  have b207 : ¬ v 207 := u3x0 h.g29.c3811 (neg2 b88) b45
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b208 : ¬ v 208 := u4x1 (d17240 v h) b90 b207 b206
  have b13 : ¬ v 13 := u7x2 (d14020 v h) b230 b14 b194 b12 (neg2 b11) b122
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b153 : v 153 := u4x3 (d19536 v h) b13 b39 b189
  have b252 : ¬ v 252 := u4x2 (d16912 v h) b274 b275 b13
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b91 : ¬ v 91 := u4x1 (d17048 v h) b252 b351 b352
  have b92 : ¬ v 92 := u3x1 h.g25.c3455 (neg2 b152) b49
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d21611 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 77 ∨ v 90 ∨ ¬ v 82 ∨ v 49 ∨ v 12 ∨ ¬ v 8 ∨ ¬ v 69 ∨ v 194 ∨ v 230 ∨ v 86 ∨ v 39 ∨ v 14 ∨ v 31 ∨ v 75 ∨ ¬ v 79 ∨ v 41 ∨ v 2 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b237 : ¬ v 237 := u3x0 h.g31.c4001 (neg2 b82) b36
  have b45 : v 45 := u15x0 (d21610 v h) b206 b90 b49 b12 b194 b230 b86 (neg2 b88) b72 b39 b14 b41 b2 b189
  have b44 : ¬ v 44 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b45)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b168 : v 168 := u5x2 h.g44.c6045 b31 b39 b204 b240
  have b132 : v 132 := u6x4 (d20434 v h) (neg2 b158) b204 (neg2 b17) b41 b240
  have b167 : v 167 := u6x3 (d17178 v h) (neg2 b77) b28 (neg2 b168) b165 b166
  have b129 : v 129 := u5x3 (d17120 v h) b81 b131 b130 (neg2 b132)
  have b76 : ¬ v 76 := u3x1 h.g26.c3551 (neg2 b167) b20
  have b74 : ¬ v 74 := u3x1 h.g24.c3303 (neg2 b129) b20
  have b6 : v 6 := u5x0 h.g11.c1156 (neg2 b69) b12 b75 b76
  have b27 : v 27 := u5x0 h.g15.c1710 (neg2 b77) b74 (neg2 b79) b76
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d21612 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 30 ∨ ¬ v 8 ∨ v 120 ∨ v 156 ∨ v 75 ∨ v 112 ∨ v 2 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b58 : ¬ v 58 := u3x0 (d20381 v h) (neg2 b57) (neg2 b17)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b73 : v 73 := u7x5 (d17876 v h) (neg2 b25) b75 (neg2 b57) b76 (neg2 b6) (neg2 b3)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b96 : ¬ v 96 := u8x0 (d17414 v h) b154 b58 b4 b118 b156 b120 (neg2 b70)
  have b93 : ¬ v 93 := u5x1 h.g21.c2944 b59 b62 b75 b76
  have b111 : v 111 := u5x3 (d17375 v h) b20 (neg2 b73) b110 b112
  have b95 : ¬ v 95 := u3x1 h.g22.c3183 (neg2 b111) b60
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d21613 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 49 ∨ v 80 ∨ v 41 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u5x0 (d21599 v h) b21 b189 b20 (neg2 b17)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b42 : ¬ v 42 := u7x0 (d21600 v h) (neg2 b37) b68 (neg2 b23) b41 (neg2 b34) b66
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : v 47 := u5x2 h.g43.c5901 b14 b39 b194 b230
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : v 69 := u9x0 (d21605 v h) (neg2 b23) (neg2 b79) b112 b41 (neg2 b34) b2 (neg2 b3) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b30 : v 30 := u22x0 (d21608 v h) (neg2 b8) (neg2 b47) b194 b230 b165 (neg2 b37) b68 (neg2 b88) b72 b39 b31 b75 (neg2 b79) b80 b41 b81 (neg2 b70) b66 b122 b20 (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b22 : ¬ v 22 := u13x7 (d19037 v h) b4 b122 b192 b228 (neg2 b23) b190 b226 b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b77 : v 77 := u23x0 (d21609 v h) b115 b49 b130 b166 b238 b202 (neg2 b8) b194 b230 b165 (neg2 b37) (neg2 b88) b39 b31 b75 b80 b41 b81 (neg2 b70) b122 b20 (neg2 b17)
  have b10 : ¬ v 10 := u21x0 (d21611 v h) (neg2 b77) b90 (neg2 b82) b49 b12 (neg2 b8) (neg2 b69) b194 b230 b86 b39 b14 b31 b75 (neg2 b79) b41 b2 b189 b20 (neg2 b17)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b29 : ¬ v 29 := u4x0 h.g6.c555 (neg2 b30) (neg2 b45) (neg2 b46)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b106 : v 106 := u4x0 (d17357 v h) b107 (neg2 b77) b27
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b168 : ¬ v 168 := u5x2 h.g39.c5079 b20 b36 b199 b235
  have b57 : ¬ v 57 := u12x0 (d21612 v h) (neg2 b6) b76 (neg2 b30) (neg2 b8) b120 b156 b75 b112 b2 b20 (neg2 b17)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b7 : ¬ v 7 := u18x5 (d21602 v h) (neg2 b35) b27 b19 b196 (neg2 b6) b93 b22 b194 b230 (neg2 b37) (neg2 b88) b14 b75 (neg2 b79) b80 b2 b20
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b55 : v 55 := u5x3 h.g43.c5997 b31 b132 b168 b240
  have b50 : v 50 := u5x3 h.g36.c4552 b26 b132 b42 b240
  exact u3x3 (d20391 v h) (neg2 b50) (neg2 b23) (neg2 b55)

theorem d21614 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 80 ∨ v 41 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : ¬ v 2 := u5x0 (d21599 v h) b21 b189 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b115 : v 115 := u8x0 (d21613 v h) b49 b80 b41 b21 b189 b20 (neg2 b17)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d21615 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u5x0 (d21599 v h) b21 b189 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b42 : ¬ v 42 := u7x0 (d21600 v h) (neg2 b37) b68 (neg2 b23) b41 (neg2 b34) b66
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b47 : v 47 := u5x2 h.g43.c5901 b14 b39 b194 b230
  have b69 : v 69 := u9x0 (d21605 v h) (neg2 b23) (neg2 b79) b112 b41 (neg2 b34) b2 (neg2 b3) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b30 : v 30 := u22x0 (d21608 v h) (neg2 b8) (neg2 b47) b194 b230 b165 (neg2 b37) b68 (neg2 b88) b72 b39 b31 b75 (neg2 b79) b80 b41 b81 (neg2 b70) b66 b122 b20 (neg2 b17)
  have b49 : v 49 := u7x0 (d21614 v h) b80 b41 b21 b189 b20 (neg2 b17)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b89 : ¬ v 89 := u5x1 h.g19.c2544 b50 b54 b55 b72
  have b53 : v 53 := u5x1 h.g19.c2571 b50 b54 b55 b72
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b29 : ¬ v 29 := u4x1 h.g6.c564 (neg2 b25) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b111 : ¬ v 111 := u3x0 h.g22.c3182 (neg2 b91) b52
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  exact u8x8 (d16756 v h) (neg2 b49) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)

theorem d21616 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 37 ∨ ¬ v 87 ∨ ¬ v 24 ∨ v 41 ∨ ¬ v 34 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  exact u5x5 h.g17.c2146 b41 b45 b66 (neg2 b87) b48

theorem d21617 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 255 ∨ v 254 ∨ v 32 ∨ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b77 : ¬ v 77 := u5x0 (d17318 v h) b32 (neg2 b256) b254 b255
  have b93 : v 93 := u4x0 (d17312 v h) (neg2 b256) b254 b255
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  exact u2x2 (d7931 v h) (neg2 b93) b57

theorem d21618 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 256 ∨ v 242 ∨ v 94 ∨ v 32 ∨ ¬ v 80 ∨ v 370 ∨ v 270 ∨ v 274 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b244 : ¬ v 244 := u4x1 (d17288 v h) b94 b243 b242
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b369 : v 369 := u5x2 (d17076 v h) b256 b371 (neg2 b80) b370
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b148 : ¬ v 148 := u5x1 (d17382 v h) b32 b271 b272 b270
  exact u2x2 h.g54.c7324 (neg2 b369) b148

theorem d21619 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 29 ∨ v 194 ∨ v 230 ∨ v 122 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b45)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21620 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b2 : ¬ v 2 := u5x0 (d21599 v h) b21 b189 b20 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b80 : v 80 := u6x0 (d21615 v h) b41 b21 b189 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b58 : ¬ v 58 := u7x0 (d21444 v h) b67 (neg2 b37) (neg2 b24) (neg2 b34) b66 (neg2 b17)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b42 : ¬ v 42 := u7x0 (d21616 v h) (neg2 b37) (neg2 b87) (neg2 b24) b41 (neg2 b34) b66
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b256 : ¬ v 256 := u8x0 (d21617 v h) b255 b254 b32 b79 (neg2 b70) (neg2 b3) (neg2 b17)
  have b29 : v 29 := u10x0 (d21618 v h) b256 b242 b94 b32 (neg2 b80) b370 b270 b274 b21
  have b30 : ¬ v 30 := u6x0 (d21619 v h) (neg2 b29) b194 b230 b122 (neg2 b3)
  have b77 : ¬ v 77 := u5x1 h.g14.c1646 b26 b30 b71 b32
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  have b60 : v 60 := u5x0 h.g21.c2981 b77 b78 b79 (neg2 b96)
  have b61 : v 61 := u5x1 h.g20.c2792 b57 b66 b67 (neg2 b96)
  exact u4x4 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60) (neg2 b61)

theorem d21621 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 41 ∨ v 261 ∨ ¬ v 70 ∨ v 154 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b77 : v 77 := u6x3 (d20924 v h) (neg2 b3) b78 (neg2 b41) b80 (neg2 b17)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b143 : ¬ v 143 := u3x0 h.g25.c3396 (neg2 b88) b47
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d21622 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b2 : ¬ v 2 := u5x0 (d21599 v h) b21 b189 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b41 : v 41 := u5x0 (d21620 v h) b21 b189 b20 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b80 : v 80 := u8x0 (d21621 v h) (neg2 b41) b261 (neg2 b70) b154 b21 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b77 : v 77 := u6x5 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b78
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21623 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 79 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d21624 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 79 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21625 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 21 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b42 : ¬ v 42 := u5x0 (d21623 v h) b79 (neg2 b2) b80 (neg2 b21)
  have b50 : ¬ v 50 := u5x0 (d21624 v h) b79 (neg2 b2) b80 (neg2 b21)
  have b34 : v 34 := u5x1 h.g36.c4608 b26 b42 b50 b58
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d21626 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 118 ∨ v 45 ∨ v 34 ∨ ¬ v 70 ∨ v 206 ∨ v 242 ∨ v 120 ∨ v 136 ∨ v 10 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b207 : ¬ v 207 := u3x0 h.g29.c3811 (neg2 b88) b45
  have b243 : ¬ v 243 := u3x0 h.g32.c4043 (neg2 b88) b45
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b172 : v 172 := u4x1 h.g39.c5097 b136 b208 b244
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u3x3 (d12729 v h) (neg2 b172) b10 b261

theorem d21627 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 15 ∨ ¬ v 66 ∨ ¬ v 16 ∨ v 230 ∨ v 23 ∨ v 194 ∨ ¬ v 42 ∨ ¬ v 2 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b5 : v 5 := u4x3 (d8473 v h) b13 (neg2 b66) b23
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b8 : ¬ v 8 := u4x2 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b16)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b16)
  have b36 : v 36 := u5x1 h.g39.c5007 b8 b44 b194 b230
  have b35 : v 35 := u5x1 h.g37.c4763 b6 b43 b194 b230
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d21628 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 183 ∨ v 255 ∨ v 219 ∨ ¬ v 16 ∨ ¬ v 38 ∨ v 230 ∨ ¬ v 77 ∨ v 23 ∨ v 194 ∨ ¬ v 84 ∨ v 272 ∨ ¬ v 122 ∨ ¬ v 30 ∨ v 45 ∨ ¬ v 42 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b15 : v 15 := u5x1 (d16815 v h) b219 (neg2 b66) b183 b255
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b13 : v 13 := u10x0 (d21627 v h) (neg2 b15) (neg2 b66) (neg2 b16) b230 b23 b194 (neg2 b42) (neg2 b2) b80
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b44 : v 44 := u5x0 h.g18.c2392 b45 b78 b47 b48
  have b46 : v 46 := u5x2 h.g17.c2167 b41 b45 b47 b48
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b28 : ¬ v 28 := u4x0 h.g6.c552 (neg2 b30) (neg2 b44) (neg2 b46)
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b168 : ¬ v 168 := u4x0 (d19600 v h) b7 b189 b36
  have b201 : ¬ v 201 := u3x0 h.g29.c3765 (neg2 b66) b7
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d21629 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 86 ∨ v 148 ∨ v 184 ∨ v 32 ∨ ¬ v 77 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4110 (neg2 b86) b48
  have b218 : ¬ v 218 := u3x0 h.g30.c3878 (neg2 b86) b48
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b220 : ¬ v 220 := u5x2 (d15377 v h) b32 b218 (neg2 b77) (neg2 b79)
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21630 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 148 ∨ v 184 ∨ ¬ v 16 ∨ ¬ v 77 ∨ v 73 ∨ v 23 ∨ v 88 ∨ v 12 ∨ v 45 ∨ ¬ v 42 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 85 ∨ v 80 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b87 : ¬ v 87 := u5x3 h.g18.c2387 b44 b45 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b48 : v 48 := u7x0 (d21629 v h) (neg2 b86) b148 b184 b32 (neg2 b77) (neg2 b79)
  have b14 : ¬ v 14 := u4x0 h.g3.c308 (neg2 b16) (neg2 b47) (neg2 b48)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b6 : v 6 := u5x0 h.g10.c1135 b73 b12 b14 b76
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x2 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b48)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u4x0 (d17357 v h) b107 (neg2 b77) b27
  exact u3x3 h.g22.c3140 (neg2 b106) (neg2 b86) b43

theorem d21631 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 172 ∨ ¬ v 70 ∨ v 206 ∨ v 242 ∨ v 9 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21632 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 194 ∨ v 88 ∨ v 229 ∨ ¬ v 84 ∨ v 146 ∨ v 158 ∨ ¬ v 42 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b68 : ¬ v 68 := u7x0 (d21631 v h) b172 (neg2 b70) b206 b242 b9 b10
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1487 b20 b22 b23 b80
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b16 : v 16 := u10x0 (d21535 v h) b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b184 : ¬ v 184 := u5x0 (d21536 v h) b32 (neg2 b261) b24 b26
  have b66 : ¬ v 66 := u22x0 (d21628 v h) b183 b255 b219 (neg2 b16) (neg2 b38) b230 (neg2 b77) b23 b194 (neg2 b84) b272 (neg2 b122) (neg2 b30) b45 (neg2 b42) (neg2 b79) (neg2 b2) b41 b80 b189 b26
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b44 : v 44 := u17x0 (d21630 v h) b148 b184 (neg2 b16) (neg2 b77) b73 b23 b88 b12 b45 (neg2 b42) (neg2 b70) (neg2 b79) (neg2 b2) b85 b80 (neg2 b3)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d21633 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 42 ∨ ¬ v 2 ∨ ¬ v 21 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  exact u4x4 (d19581 v h) b13 b39 b47 b189

theorem d21634 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 42 ∨ v 34 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b23 : ¬ v 23 := u5x0 (d21633 v h) (neg2 b42) (neg2 b2) (neg2 b21) b189
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b157 : ¬ v 157 := u11x0 (d21626 v h) b118 b45 b34 (neg2 b70) b206 b242 b120 b136 b10 b4
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b88 : v 88 := u15x2 (d21632 v h) b23 b194 b229 (neg2 b84) b146 b158 (neg2 b42) (neg2 b70) (neg2 b2) b41 b80 b189 b20 (neg2 b17)
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b16 : v 16 := u10x0 (d21535 v h) b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b66 : v 66 := u5x2 h.g17.c2142 b41 b45 b67 (neg2 b88)
  exact u22x22 (d21628 v h) (neg2 b66) b183 b255 b219 (neg2 b16) (neg2 b38) b230 (neg2 b77) b23 b194 (neg2 b84) b272 (neg2 b122) (neg2 b30) b45 (neg2 b42) (neg2 b79) (neg2 b2) b41 b80 b189 b26

theorem d21635 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 34 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b23 : ¬ v 23 := u5x0 (d21633 v h) (neg2 b42) (neg2 b2) (neg2 b21) b189
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b82 : v 82 := u10x0 (d21634 v h) (neg2 b42) b34 (neg2 b70) (neg2 b2) b41 b80 b189 b20 (neg2 b17)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d21636 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 184 ∨ ¬ v 46 ∨ v 146 ∨ v 230 ∨ v 194 ∨ v 122 ∨ ¬ v 77 ∨ ¬ v 30 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b32 : ¬ v 32 := u4x1 h.g6.c559 (neg2 b30) (neg2 b46) (neg2 b48)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b220 : ¬ v 220 := u5x2 (d15377 v h) b32 b218 (neg2 b77) (neg2 b79)
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b148 : ¬ v 148 := u5x2 (d17158 v h) (neg2 b77) b32 b147 b146
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21639 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 69 ∨ ¬ v 46 ∨ v 226 ∨ v 190 ∨ v 118 ∨ ¬ v 30 ∨ ¬ v 88 ∨ v 42 ∨ ¬ v 70 ∨ v 192 ∨ v 120 ∨ v 228 ∨ ¬ v 79 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b27 : ¬ v 27 := u4x0 h.g6.c548 (neg2 b30) (neg2 b43) (neg2 b46)
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d21640 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 148 ∨ v 24 ∨ v 32 ∨ v 184 ∨ ¬ v 77 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b220 : ¬ v 220 := u5x2 (d15377 v h) b32 b218 (neg2 b77) (neg2 b79)
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21641 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 30 ∨ ¬ v 88 ∨ v 42 ∨ v 34 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 41 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b73 : ¬ v 73 := u5x1 h.g13.c1487 b20 b22 b23 b80
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b16 : v 16 := u11x0 (d21636 v h) b184 (neg2 b46) b146 b230 b194 b122 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u5x2 (d17158 v h) (neg2 b77) b32 b147 b146
  have b74 : ¬ v 74 := u10x0 (d21640 v h) b148 b24 b32 b184 (neg2 b77) (neg2 b70) (neg2 b79) (neg2 b3) (neg2 b17)
  have b27 : v 27 := u5x0 h.g14.c1685 b73 b74 (neg2 b79) b32
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u8x4 (d18492 v h) (neg2 b30) b230 b194 b122 (neg2 b27) (neg2 b25) (neg2 b3)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d21642 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 42 ∨ v 34 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b23 : v 23 := u11x0 (d21641 v h) (neg2 b30) (neg2 b88) b42 b34 (neg2 b70) (neg2 b79) b41 b80 b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b77 : v 77 := u6x0 (d21572 v h) (neg2 b23) b80 b34 (neg2 b2) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b45 : v 45 := u11x2 (d21626 v h) (neg2 b157) b118 b34 (neg2 b70) b206 b242 b120 b136 b10 b4
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b47 : ¬ v 47 := u4x3 h.g5.c444 (neg2 b21) (neg2 b23) (neg2 b45)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d21643 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 158 ∨ v 42 ∨ v 34 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 136 ∨ v 41 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b16 : v 16 := u10x0 (d21535 v h) b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85
  have b92 : ¬ v 92 := u4x0 (d20897 v h) (neg2 b121) (neg2 b116) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b184 : ¬ v 184 := u5x0 (d21536 v h) b32 (neg2 b261) b24 b26
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b148 : ¬ v 148 := u5x2 (d17158 v h) (neg2 b77) b32 b147 b146
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b256 : ¬ v 256 := u6x0 (d16932 v h) b32 (neg2 b77) b286 b285 b287
  have b343 : v 343 := u6x5 (d17031 v h) (neg2 b244) b29 (neg2 b79) b341 b342
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  exact u3x3 h.g52.c7115 (neg2 b343) (neg2 b220) b32

theorem d21644 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b42 : ¬ v 42 := u9x0 (d21635 v h) b34 (neg2 b70) (neg2 b2) b41 b80 b189 b20 (neg2 b17)
  have b157 : ¬ v 157 := u10x0 (d21642 v h) b42 b34 (neg2 b70) (neg2 b2) b41 b80 (neg2 b21) b20 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b77 : ¬ v 77 := u11x0 (d21643 v h) b158 b42 b34 (neg2 b70) (neg2 b79) b136 b41 (neg2 b21) (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  exact u6x6 (d21572 v h) b77 (neg2 b23) b80 b34 (neg2 b2) b26

theorem d21645 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 46 ∨ ¬ v 88 ∨ ¬ v 158 ∨ ¬ v 77 ∨ ¬ v 30 ∨ v 68 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b66 : v 66 := u5x2 h.g15.c1819 b33 b37 (neg2 b83) b68
  have b36 : v 36 := u5x0 h.g17.c2062 b37 b78 (neg2 b83) b80
  have b38 : v 38 := u5x2 h.g15.c1837 b33 b37 (neg2 b83) b68
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b44 : ¬ v 44 := u4x2 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b46)
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b237 : ¬ v 237 := u3x0 h.g31.c3997 (neg2 b66) b7
  have b201 : ¬ v 201 := u3x0 h.g29.c3765 (neg2 b66) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  exact u6x6 (d20434 v h) (neg2 b158) b204 (neg2 b17) b41 b132 b240

theorem d21646 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 46 ∨ v 122 ∨ v 230 ∨ v 194 ∨ ¬ v 77 ∨ ¬ v 30 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u11x11 (d21636 v h) b16 b184 (neg2 b46) b146 b230 b194 b122 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)

theorem d21647 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 88 ∨ v 230 ∨ v 194 ∨ v 226 ∨ v 190 ∨ ¬ v 30 ∨ v 42 ∨ v 118 ∨ ¬ v 70 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 4 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u8x4 (d18492 v h) (neg2 b30) b230 b194 b122 (neg2 b27) (neg2 b25) (neg2 b3)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d21648 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ ¬ v 77 ∨ v 42 ∨ v 68 ∨ ¬ v 34 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b158 : v 158 := u5x2 h.g40.c5233 b10 b37 b194 b230
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b83 : ¬ v 83 := u14x0 (d21645 v h) (neg2 b46) (neg2 b88) (neg2 b158) (neg2 b77) (neg2 b30) b68 b37 (neg2 b34) (neg2 b79) (neg2 b2) b41 b80 (neg2 b17)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b16 : v 16 := u9x0 (d21646 v h) (neg2 b46) b122 b230 b194 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b27 : ¬ v 27 := u15x0 (d21647 v h) (neg2 b88) b230 b194 b226 b190 (neg2 b30) b42 b118 (neg2 b70) b192 b120 b228 b4 (neg2 b3)
  have b74 : v 74 := u5x2 h.g15.c1739 b27 b29 (neg2 b79) b32
  have b148 : v 148 := u10x1 (d21640 v h) (neg2 b74) b24 b32 b184 (neg2 b77) (neg2 b70) (neg2 b79) (neg2 b3) (neg2 b17)
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  exact u4x4 (d17152 v h) b81 (neg2 b148) b147 b146

theorem d21649 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 77 ∨ v 286 ∨ v 118 ∨ ¬ v 70 ∨ v 206 ∨ v 120 ∨ v 228 ∨ v 156 ∨ v 285 ∨ v 154 ∨ v 10 ∨ ¬ v 21 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b287 : v 287 := u6x5 (d16935 v h) b26 (neg2 b230) (neg2 b77) b286 b285
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b208 : v 208 := u2x1 h.g47.c6644 (neg2 b287)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b207 : v 207 := u5x3 (d17241 v h) b10 (neg2 b70) (neg2 b208) b206
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  exact u3x3 h.g29.c3812 (neg2 b207) (neg2 b96) b61

theorem d21650 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 42 ∨ v 68 ∨ v 286 ∨ ¬ v 153 ∨ ¬ v 34 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u15x0 (d21649 v h) (neg2 b77) b286 b118 (neg2 b70) b206 b120 b228 b156 b285 b154 b10 (neg2 b21) b4 b26
  have b194 : v 194 := u13x1 (d21648 v h) b230 (neg2 b77) b42 b68 (neg2 b34) (neg2 b70) (neg2 b2) b41 b80 (neg2 b21) (neg2 b3) (neg2 b17)
  have b287 : ¬ v 287 := u3x0 h.g47.c6646 (neg2 b194) b26
  have b193 : v 193 := u6x5 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192
  have b244 : v 244 := u5x0 (d16929 v h) (neg2 b77) b286 b285 b287
  have b88 : ¬ v 88 := u3x1 h.g28.c3720 (neg2 b193) b42
  have b243 : v 243 := u5x3 (d17289 v h) b10 (neg2 b70) (neg2 b244) b242
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b84 : ¬ v 84 := u3x1 h.g32.c4042 (neg2 b243) b37
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b67 : ¬ v 67 := u2x1 (d16340 v h) (neg2 b151)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d21651 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b34 : v 34 := u8x0 (d21644 v h) (neg2 b70) (neg2 b2) b41 b80 b189 b20 (neg2 b17)
  have b153 : v 153 := u5x2 (d20428 v h) (neg2 b34) (neg2 b2) b189 (neg2 b21)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b172 : ¬ v 172 := u4x0 (d19541 v h) b37 b9 b189
  have b45 : v 45 := u4x1 (d19515 v h) b37 b9 b189
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b68 : ¬ v 68 := u7x0 (d21631 v h) b172 (neg2 b70) b206 b242 b9 b10
  have b42 : ¬ v 42 := u3x2 (d20377 v h) (neg2 b21) (neg2 b45)
  have b77 : ¬ v 77 := u13x0 (d21650 v h) b42 b68 b286 (neg2 b153) (neg2 b34) (neg2 b70) (neg2 b2) b41 b80 (neg2 b21) (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g5.c444 (neg2 b21) (neg2 b23) (neg2 b45)
  exact u4x4 (d19581 v h) b13 b39 b47 b189

theorem d21652 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b70 : ¬ v 70 := u7x0 (d21651 v h) (neg2 b2) b41 b80 b189 b20 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b34 : v 34 := u6x3 (d21572 v h) b77 (neg2 b23) b80 (neg2 b2) b26
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  exact u5x5 h.g17.c2065 b36 b37 b78 b39 b80

theorem d21653 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 79 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d21654 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 30 ∨ v 230 ∨ v 194 ∨ v 86 ∨ v 49 ∨ v 79 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 41 ∨ v 80 ∨ v 10 ∨ v 29 ∨ v 189 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b45 : v 45 := u5x2 h.g40.c5251 b10 b37 b194 b230
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b156 : v 156 := u9x1 (d19372 v h) b157 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b72 : v 72 := u5x4 h.g14.c1671 b26 b29 b30 b71
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c274 (neg2 b8) (neg2 b36) (neg2 b40)
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b91 : ¬ v 91 := u5x1 (d14370 v h) b49 (neg2 b153) b33 (neg2 b68)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d21655 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 116 ∨ v 30 ∨ v 230 ∨ v 194 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 8 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 41 ∨ v 10 ∨ v 29 ∨ v 189 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b45 : v 45 := u5x2 h.g40.c5251 b10 b37 b194 b230
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b72 : v 72 := u5x4 h.g14.c1671 b26 b29 b30 b71
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c274 (neg2 b8) (neg2 b36) (neg2 b40)
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b91 : ¬ v 91 := u5x1 (d14370 v h) b49 (neg2 b153) b33 (neg2 b68)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d21656 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 230 ∨ v 194 ∨ v 86 ∨ v 49 ∨ v 79 ∨ v 73 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 41 ∨ v 80 ∨ v 10 ∨ v 29 ∨ v 189 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : v 88 := u17x0 (d21654 v h) b30 b230 b194 b86 b49 b79 b37 b33 b2 b41 b80 b10 b29 b189 b4 b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b156 : ¬ v 156 := u18x0 (d21655 v h) b116 b30 b230 b194 b49 (neg2 b7) (neg2 b36) (neg2 b8) b37 b33 b2 b41 b10 b29 b189 b4 b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u9x0 (d19372 v h) b156 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b71 : v 71 := u5x3 h.g14.c1671 b26 b29 b30 b72
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b5 : ¬ v 5 := u6x1 (d19982 v h) b80 b10 b79 (neg2 b6) b78
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u3x3 h.g22.c3139 (neg2 b106) (neg2 b82) b35

theorem d21657 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 46 ∨ ¬ v 30 ∨ ¬ v 45 ∨ v 230 ∨ v 194 ∨ v 86 ∨ v 49 ∨ ¬ v 8 ∨ v 79 ∨ ¬ v 77 ∨ v 286 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b156 : v 156 := u9x1 (d19372 v h) b157 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b16 : ¬ v 16 := u4x1 h.g3.c274 (neg2 b8) (neg2 b36) (neg2 b40)
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b32 : ¬ v 32 := u4x1 h.g6.c559 (neg2 b30) (neg2 b46) (neg2 b48)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b91 : ¬ v 91 := u5x1 (d14370 v h) b49 (neg2 b153) b33 (neg2 b68)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b208 : ¬ v 208 := u5x2 (d17244 v h) (neg2 b82) b37 b207 b206
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  exact u6x6 (d16932 v h) (neg2 b256) b32 (neg2 b77) b286 b285 b287

theorem d21658 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 116 ∨ ¬ v 46 ∨ ¬ v 30 ∨ ¬ v 45 ∨ v 230 ∨ v 194 ∨ v 49 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 77 ∨ v 286 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 41 ∨ v 189 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b16 : ¬ v 16 := u4x1 h.g3.c274 (neg2 b8) (neg2 b36) (neg2 b40)
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b32 : ¬ v 32 := u4x1 h.g6.c559 (neg2 b30) (neg2 b46) (neg2 b48)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b91 : ¬ v 91 := u5x1 (d14370 v h) b49 (neg2 b153) b33 (neg2 b68)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b208 : ¬ v 208 := u5x2 (d17244 v h) (neg2 b82) b37 b207 b206
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  exact u6x6 (d16932 v h) (neg2 b256) b32 (neg2 b77) b286 b285 b287

theorem d21659 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ v 86 ∨ v 49 ∨ v 79 ∨ ¬ v 77 ∨ v 73 ∨ v 23 ∨ v 37 ∨ v 33 ∨ v 2 ∨ v 41 ∨ v 80 ∨ v 10 ∨ v 29 ∨ v 189 ∨ v 4 ∨ ¬ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b45 : v 45 := u5x2 h.g40.c5251 b10 b37 b194 b230
  have b30 : v 30 := u17x0 (d21656 v h) b230 b194 b86 b49 b79 b73 b37 b33 b2 b41 b80 b10 b29 b189 b4 b26
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b88 : v 88 := u19x0 (d21657 v h) (neg2 b46) (neg2 b30) (neg2 b45) b230 b194 b86 b49 (neg2 b8) b79 (neg2 b77) b286 b37 b33 b2 b41 b80 b189 b4
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b156 : ¬ v 156 := u18x0 (d21658 v h) b116 (neg2 b46) (neg2 b30) (neg2 b45) b230 b194 b49 (neg2 b36) (neg2 b8) (neg2 b77) b286 b37 b33 b2 b41 b189 b4
  have b157 : v 157 := u9x0 (d19372 v h) b156 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c273 (neg2 b8) (neg2 b36) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b6 : v 6 := u5x0 h.g10.c1135 b73 b12 b14 b76
  have b5 : ¬ v 5 := u6x1 (d19982 v h) b80 b10 b79 (neg2 b6) b78
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b106 : v 106 := u3x1 (d13988 v h) b5 (neg2 b67)
  exact u3x3 h.g22.c3139 (neg2 b106) (neg2 b82) b35

theorem d21660 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 79 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21661 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 194 ∨ v 42 ∨ v 79 ∨ v 37 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ v 85 ∨ v 80 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b156 : v 156 := u9x1 (d19372 v h) b157 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b193 : v 193 := u6x5 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  exact u3x3 h.g28.c3715 (neg2 b193) (neg2 b68) b2

theorem d21662 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 77 ∨ v 73 ∨ v 23 ∨ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 21 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b49 : ¬ v 49 := u8x0 (d18175 v h) (neg2 b21) (neg2 b8) b79 b80 b78 (neg2 b17) (neg2 b3)
  have b42 : ¬ v 42 := u5x0 (d21653 v h) b79 (neg2 b34) b80 (neg2 b21)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b50 : ¬ v 50 := u5x0 (d21660 v h) b79 (neg2 b34) b80 (neg2 b21)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b194 : v 194 := u19x1 (d21659 v h) b230 b86 b49 b79 (neg2 b77) b73 b23 b37 b33 b2 b41 b80 b10 b29 b189 b4 (neg2 b3) b26
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b287 : ¬ v 287 := u3x0 h.g47.c6646 (neg2 b194) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b136 : ¬ v 136 := u5x0 (d17381 v h) b29 b271 b272 b270
  have b305 : v 305 := u5x2 (d9995 v h) b4 (neg2 b194) b308 b2
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b30 : v 30 := u5x1 (d17380 v h) (neg2 b140) b271 b272 b270
  have b88 : v 88 := u11x0 (d21661 v h) (neg2 b194) b42 b79 b37 b33 (neg2 b34) b2 b85 b80 b4
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b32 : v 32 := u6x1 (d16932 v h) (neg2 b256) (neg2 b77) b286 b285 b287
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  exact u4x4 h.g1.c83 (neg2 b11) (neg2 b15) (neg2 b30) (neg2 b32)

theorem d21663 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ v 182 ∨ ¬ v 11 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 79 ∨ ¬ v 77 ∨ v 37 ∨ ¬ v 70 ∨ v 122 ∨ v 226 ∨ v 190 ∨ v 118 ∨ v 85 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b45 : v 45 := u5x2 h.g40.c5251 b10 b37 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b42 : ¬ v 42 := u3x2 (d20377 v h) (neg2 b21) (neg2 b45)
  have b16 : v 16 := u9x0 (d21646 v h) (neg2 b46) b122 b230 b194 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b27 : ¬ v 27 := u15x0 (d21647 v h) (neg2 b88) b230 b194 b226 b190 (neg2 b30) b42 b118 (neg2 b70) b192 b120 b228 b4 (neg2 b3)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b8 : v 8 := u5x0 h.g38.c4953 b122 b44 b194 b230
  have b74 : v 74 := u5x2 h.g15.c1739 b27 b29 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d21664 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 115 ∨ v 116 ∨ v 156 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ v 41 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  exact u10x10 (d19189 v h) b115 b45 (neg2 b42) b33 b156 b116 b41 b37 (neg2 b34) b2

theorem d21665 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u6x0 (d21652 v h) b41 b80 b189 b20 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b73 : ¬ v 73 := u5x1 h.g13.c1469 b20 b78 b23 b80
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b79 : v 79 := u11x0 (d21662 v h) (neg2 b77) b73 b23 b2 b41 b80 (neg2 b21) b189 (neg2 b3) (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b42 : ¬ v 42 := u9x0 (d21664 v h) b115 b116 b156 b33 (neg2 b34) b2 b41 (neg2 b21)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u18x18 (d21663 v h) b230 b194 b182 (neg2 b11) (neg2 b7) (neg2 b30) (neg2 b79) (neg2 b77) b37 (neg2 b70) b122 b226 b190 b118 b85 (neg2 b21) (neg2 b3) (neg2 b17)

theorem d21666 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : ¬ v 2 := u6x0 (d21652 v h) b41 b80 b189 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b23 : v 23 := u6x0 (d21665 v h) b41 b80 b189 b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b9 : ¬ v 9 := u4x0 h.g0.c52 (neg2 b13) (neg2 b21) (neg2 b23)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b45 : v 45 := u4x1 (d19515 v h) b37 b9 b189
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b42 : ¬ v 42 := u3x2 (d20377 v h) (neg2 b21) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g5.c444 (neg2 b21) (neg2 b23) (neg2 b45)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d21667 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 27 ∨ v 28 ∨ v 166 ∨ v 161 ∨ v 120 ∨ ¬ v 77 ∨ v 42 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b168 : ¬ v 168 := u6x2 (d17178 v h) (neg2 b77) b28 b167 b165 b166
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  exact u5x5 (d17383 v h) b26 (neg2 b122) b271 b272 b270

theorem d21668 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b41 : v 41 := u5x0 (d21666 v h) b80 b189 b20 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b77 : v 77 := u6x3 (d20924 v h) (neg2 b3) b78 (neg2 b41) b80 (neg2 b17)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u7x4 (d16043 v h) (neg2 b41) (neg2 b3) b78 (neg2 b70) b80 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b87 : ¬ v 87 := u5x3 h.g18.c2243 b42 b45 b46 b72
  have b71 : v 71 := u5x3 h.g17.c2240 b42 b45 b46 b72
  have b47 : v 47 := u5x3 h.g18.c2246 b42 b45 b46 b72
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b8 : v 8 := u5x0 h.g12.c1258 b10 (neg2 b70) (neg2 b71) b80
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b73 : ¬ v 73 := u5x1 h.g13.c1469 b20 b78 b23 b80
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b261 : ¬ v 261 := u10x0 (d21667 v h) b27 b28 b166 b161 b120 (neg2 b77) b42 b4 b26
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u7x4 (d19101 v h) (neg2 b158) b156 b154 (neg2 b41) (neg2 b3) b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  exact u11x11 (d20232 v h) b28 (neg2 b77) b131 b239 b203 b237 b129 b201 (neg2 b79) b27 b43

theorem d21669 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 118 ∨ v 34 ∨ ¬ v 42 ∨ v 79 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b8 : v 8 := u8x1 (d15433 v h) b77 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  exact u11x11 (d21523 v h) (neg2 b42) (neg2 b8) b118 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) (neg2 b3) (neg2 b17)

theorem d21670 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 118 ∨ v 82 ∨ v 34 ∨ v 45 ∨ ¬ v 70 ∨ v 136 ∨ v 207 ∨ v 243 ∨ v 121 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b172 : v 172 := u4x1 h.g39.c5097 b136 b208 b244
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u3x3 (d12729 v h) (neg2 b172) b10 b261

theorem d21672 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 66 ∨ v 68 ∨ v 162 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 83 ∨ ¬ v 261 ∨ ¬ v 77 ∨ v 45 ∨ ¬ v 70 ∨ v 9 ∨ v 41 ∨ v 207 ∨ v 243 ∨ v 10 ∨ v 29 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b86 : ¬ v 86 := u5x2 h.g17.c2153 b41 b45 (neg2 b87) b68
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b274 : v 274 := u7x6 (d21506 v h) b9 b242 b206 (neg2 b66) b207 b243
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b286 : v 286 := u5x2 (d16929 v h) b244 (neg2 b77) b285 b287
  have b270 : ¬ v 270 := u3x0 h.g45.c6508 (neg2 b172) b29
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : v 27 := u3x2 h.g47.c6639 (neg2 b286) (neg2 b163)
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  exact u3x3 h.g26.c3512 (neg2 b161) (neg2 b83) b35

theorem d21673 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 68 ∨ v 88 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 83 ∨ ¬ v 261 ∨ ¬ v 77 ∨ v 45 ∨ ¬ v 70 ∨ v 9 ∨ v 41 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 10 ∨ v 29 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u18x0 (d21672 v h) (neg2 b66) b68 b162 (neg2 b38) (neg2 b30) (neg2 b83) (neg2 b261) (neg2 b77) b45 (neg2 b70) b9 b41 b207 b243 b10 b29 b26
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b67 : v 67 := u5x3 h.g17.c2150 b41 b45 (neg2 b86) b68
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  exact u7x7 (d21506 v h) b9 b242 b206 (neg2 b66) b207 b243 b274

theorem d21674 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 70 ∨ v 9 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21675 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 88 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 83 ∨ ¬ v 261 ∨ ¬ v 77 ∨ v 45 ∨ ¬ v 70 ∨ v 9 ∨ v 41 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 10 ∨ v 29 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b66 : ¬ v 66 := u18x0 (d21673 v h) b68 b88 (neg2 b38) (neg2 b30) (neg2 b83) (neg2 b261) (neg2 b77) b45 (neg2 b70) b9 b41 b171 b207 b243 b10 b29 b26
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d21676 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 120 ∨ v 82 ∨ ¬ v 70 ∨ v 9 ∨ v 41 ∨ v 171 ∨ v 10 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b242 : v 242 := u7x4 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b9 b10
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21677 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 79 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b34 : ¬ v 34 := u3x0 (d20423 v h) (neg2 b21) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b77 : v 77 := u10x0 (d21669 v h) b118 b34 (neg2 b42) b79 (neg2 b2) b41 (neg2 b80) b20 (neg2 b17)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b156 : ¬ v 156 := u11x0 (d21670 v h) b118 b82 b34 b45 (neg2 b70) b136 b207 b243 b121 b10
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b68 : ¬ v 68 := u9x0 (d21676 v h) (neg2 b120) b82 (neg2 b70) b9 b41 b171 b10 (neg2 b17)
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b88 : v 88 := u17x1 (d21675 v h) b68 (neg2 b38) (neg2 b30) (neg2 b83) (neg2 b261) (neg2 b77) b45 (neg2 b70) b9 b41 b171 b207 b243 b10 b29 b26
  have b44 : v 44 := u5x0 h.g18.c2385 b45 b78 b79 (neg2 b88)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b28 : ¬ v 28 := u4x0 h.g6.c552 (neg2 b30) (neg2 b44) (neg2 b46)
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b237 : ¬ v 237 := u3x0 h.g31.c3997 (neg2 b66) b7
  have b201 : ¬ v 201 := u3x0 h.g29.c3765 (neg2 b66) b7
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b168 : ¬ v 168 := u4x0 (d19600 v h) b7 b189 b36
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  exact u5x5 h.g36.c4582 b26 b34 b168 b204 b240

theorem d21678 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 118 ∨ v 15 ∨ ¬ v 24 ∨ v 82 ∨ v 34 ∨ ¬ v 70 ∨ v 9 ∨ v 41 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 157 ∨ v 121 ∨ v 10 ∨ ¬ v 21 ∨ v 189 ∨ v 4 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b156 : ¬ v 156 := u11x0 (d21670 v h) b118 b82 b34 b45 (neg2 b70) b136 b207 b243 b121 b10
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b68 : ¬ v 68 := u9x0 (d21676 v h) (neg2 b120) b82 (neg2 b70) b9 b41 b171 b10 (neg2 b17)
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  exact u5x5 (d16815 v h) b219 b15 (neg2 b66) b183 b255

theorem d21679 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 34 ∨ v 79 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b45 : v 45 := u19x0 (d21678 v h) b118 b15 (neg2 b24) b82 b34 (neg2 b70) b9 b41 b171 b207 b243 b157 b121 b10 (neg2 b21) b189 b4 (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g5.c445 (neg2 b21) (neg2 b24) (neg2 b45)
  have b40 : v 40 := u4x0 (d19516 v h) b15 b48 b189
  have b158 : ¬ v 158 := u10x0 (d21516 v h) b48 b218 b254 (neg2 b70) b15 (neg2 b80) b154 b4 b26
  have b37 : ¬ v 37 := u4x2 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b40)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b68 : ¬ v 68 := u9x0 (d21676 v h) (neg2 b120) b82 (neg2 b70) b9 b41 b171 b10 (neg2 b17)
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b66 : v 66 := u5x2 h.g15.c1819 b33 b37 (neg2 b83) b68
  exact u9x9 (d21379 v h) b9 b136 b171 b207 b243 b206 b242 b170 (neg2 b66)

theorem d21680 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 77 ∨ v 34 ∨ v 42 ∨ v 79 ∨ v 9 ∨ v 41 ∨ ¬ v 80 ∨ v 10 ∨ v 29 ∨ v 4 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b156 : ¬ v 156 := u11x0 (d21670 v h) b118 b82 b34 b45 (neg2 b70) b136 b207 b243 b121 b10
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b68 : ¬ v 68 := u9x0 (d21676 v h) (neg2 b120) b82 (neg2 b70) b9 b41 b171 b10 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b44 : v 44 := u5x0 h.g18.c2385 b45 b78 b79 (neg2 b88)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b28 : ¬ v 28 := u4x0 h.g6.c552 (neg2 b30) (neg2 b44) (neg2 b46)
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b168 : ¬ v 168 := u6x2 (d17178 v h) (neg2 b77) b28 b167 b165 b166
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b371 : v 371 := u6x2 (d17081 v h) (neg2 b244) b29 b369 (neg2 b80) b370
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u3x3 h.g54.c7344 (neg2 b371) (neg2 b204) b28

theorem d21681 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 66 ∨ v 355 ∨ v 302 ∨ v 369 ∨ v 172 ∨ ¬ v 156 ∨ v 370 ∨ ¬ v 70 ∨ v 9 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 10 ∨ v 29 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : ¬ v 206 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b242 : v 242 := u7x1 (d21506 v h) b9 b206 (neg2 b66) b207 b243 b274
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b371 : v 371 := u6x2 (d17081 v h) (neg2 b244) b29 b369 (neg2 b80) b370
  have b303 : v 303 := u5x4 (d16958 v h) (neg2 b244) b9 (neg2 b66) b302
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b15 : v 15 := u3x2 h.g48.c6784 (neg2 b303) (neg2 b220)
  have b356 : v 356 := u4x2 (d17337 v h) b57 (neg2 b95) b355
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  exact u3x3 h.g53.c7223 (neg2 b356) (neg2 b220) b64

theorem d21682 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 38 ∨ v 68 ∨ v 152 ∨ ¬ v 156 ∨ v 86 ∨ v 67 ∨ ¬ v 2 ∨ ¬ v 21 ∨ v 189 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b151 : ¬ v 151 := u4x1 (d21508 v h) (neg2 b91) (neg2 b156) (neg2 b17)
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b54 : v 54 := u5x2 h.g19.c2484 b49 b53 b67 b68
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  exact u4x4 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50) (neg2 b54)

theorem d21683 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 37 ∨ ¬ v 45 ∨ ¬ v 77 ∨ v 82 ∨ v 34 ∨ v 86 ∨ v 42 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 80 ∨ ¬ v 21 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b176 : ¬ v 176 := u5x2 h.g41.c5513 b12 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b172 : ¬ v 172 := u5x2 h.g40.c5188 b10 b122 b194 b230
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b91 : ¬ v 91 := u11x0 (d21682 v h) b38 b68 b152 (neg2 b156) b86 b67 (neg2 b2) (neg2 b21) b189 (neg2 b17)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b66 : ¬ v 66 := u15x1 (d21681 v h) b206 b355 b302 b369 b172 (neg2 b156) b370 (neg2 b70) b9 (neg2 b2) (neg2 b80) b10 b29 (neg2 b17)
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b242 : v 242 := u5x4 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d21684 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 82 ∨ v 86 ∨ v 42 ∨ ¬ v 70 ∨ v 136 ∨ v 41 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 10 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b91 : ¬ v 91 := u4x0 (d20956 v h) (neg2 b120) (neg2 b115) (neg2 b17)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b242 : v 242 := u5x4 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21685 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 79 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b42 : ¬ v 42 := u7x0 (d21677 v h) b79 (neg2 b2) b41 b189 b20 (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b77 : v 77 := u8x0 (d21679 v h) b34 b79 (neg2 b2) b41 b189 b20 (neg2 b17)
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b45 : v 45 := u12x0 (d21680 v h) (neg2 b77) b34 b42 b79 b9 b41 (neg2 b80) b10 b29 b4 (neg2 b17)
  have b120 : ¬ v 120 := u12x0 (d21684 v h) b82 b86 b42 (neg2 b70) b136 b41 b171 b207 b243 b10 (neg2 b17)
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b37 : ¬ v 37 := u16x1 (d21683 v h) (neg2 b158) (neg2 b45) (neg2 b77) b82 b34 b86 b42 (neg2 b70) (neg2 b2) b41 (neg2 b80) (neg2 b21) b189 (neg2 b3) (neg2 b17)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b302 : ¬ v 302 := u2x0 (d12942 v h) (neg2 b153)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b38 : v 38 := u5x2 h.g16.c1916 b34 b37 b71 (neg2 b84)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b33 : ¬ v 33 := u4x2 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b38)
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b66 : v 66 := u5x2 h.g15.c1817 b33 b37 b67 (neg2 b84)
  have b91 : ¬ v 91 := u4x0 (d21508 v h) (neg2 b151) (neg2 b156) (neg2 b17)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  exact u15x15 (d21681 v h) b206 (neg2 b66) b355 b302 b369 b172 (neg2 b156) b370 (neg2 b70) b9 (neg2 b2) (neg2 b80) b10 b29 (neg2 b17)

theorem d21686 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 21 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b45 : v 45 := u4x1 (d19515 v h) b37 b9 b189
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c445 (neg2 b21) (neg2 b24) (neg2 b45)
  exact u4x4 (d19516 v h) b40 b15 b48 b189

theorem d21687 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 156 ∨ v 172 ∨ ¬ v 70 ∨ v 136 ∨ v 207 ∨ v 243 ∨ v 10 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b151 : v 151 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b91 : ¬ v 91 := u4x0 (d21508 v h) (neg2 b151) (neg2 b156) (neg2 b17)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b242 : v 242 := u5x4 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b57 : v 57 := u3x2 h.g25.c3448 (neg2 b151) (neg2 b95)
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21688 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 37 ∨ ¬ v 153 ∨ v 33 ∨ v 86 ∨ v 67 ∨ ¬ v 70 ∨ v 9 ∨ v 41 ∨ v 207 ∨ v 243 ∨ v 10 ∨ v 189 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b172 : ¬ v 172 := u4x0 (d19541 v h) b37 b9 b189
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b151 : ¬ v 151 := u9x0 (d21687 v h) (neg2 b156) b172 (neg2 b70) b136 b207 b243 b10 (neg2 b17)
  have b84 : ¬ v 84 := u7x4 (d19714 v h) b37 b9 b67 b151 b33 b189
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 h.g15.c1825 b33 b37 (neg2 b82) b67 b68

theorem d21689 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b42 : ¬ v 42 := u7x0 (d21677 v h) b79 (neg2 b2) b41 b189 b20 (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b34 : v 34 := u7x0 (d21685 v h) b79 (neg2 b2) b41 b189 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b153 : v 153 := u5x2 (d20428 v h) (neg2 b34) (neg2 b2) b189 (neg2 b21)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b172 : ¬ v 172 := u4x0 (d19541 v h) b37 b9 b189
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b156 : ¬ v 156 := u14x0 (d21688 v h) b37 (neg2 b153) b33 b86 b67 (neg2 b70) b9 b41 b207 b243 b10 b189 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b82 : v 82 := u12x1 (d21684 v h) (neg2 b120) b86 b42 (neg2 b70) b136 b41 b171 b207 b243 b10 (neg2 b17)
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b68 : v 68 := u5x4 h.g15.c1828 b33 b37 (neg2 b82) (neg2 b83)
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

theorem d21690 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 41 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b79 : v 79 := u6x0 (d21689 v h) (neg2 b2) b41 b189 b20 (neg2 b17)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b70 : v 70 := u5x2 h.g14.c1657 b26 b29 (neg2 b79) (neg2 b80)
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21691 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 40 ∨ v 67 ∨ ¬ v 34 ∨ v 66 ∨ v 41 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b42)
  exact u5x5 h.g17.c2143 b41 b45 b66 b67 b48

theorem d21692 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : ¬ v 2 := u5x0 (d21690 v h) b41 b189 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b42 : ¬ v 42 := u7x0 (d21691 v h) (neg2 b40) b67 (neg2 b34) b66 b41 (neg2 b21)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  exact u14x14 (d21688 v h) (neg2 b156) b37 (neg2 b153) b33 b86 b67 (neg2 b70) b9 b41 b207 b243 b10 b189 (neg2 b17)

theorem d21693 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 70 ∨ v 118 ∨ v 34 ∨ v 136 ∨ v 45 ∨ ¬ v 41 ∨ ¬ v 80 ∨ v 10 ∨ v 29 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u6x5 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b78
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b156 : ¬ v 156 := u11x0 (d21670 v h) b118 b82 b34 b45 (neg2 b70) b136 b207 b243 b121 b10
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b72 : v 72 := u5x4 h.g17.c2240 b42 b45 b46 b71
  have b88 : ¬ v 88 := u5x4 h.g18.c2241 b42 b45 b46 b71
  have b48 : v 48 := u5x4 h.g18.c2242 b42 b45 b46 b71
  have b8 : v 8 := u5x0 h.g12.c1256 b10 (neg2 b70) b79 (neg2 b72)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b168 : ¬ v 168 := u6x2 (d17178 v h) (neg2 b77) b28 b167 b165 b166
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b148 : ¬ v 148 := u5x1 h.g44.c6181 b16 b158 b194 b230
  have b184 : ¬ v 184 := u5x0 (d21536 v h) b32 (neg2 b261) b24 b26
  have b112 : v 112 := u5x4 (d17371 v h) (neg2 b85) b44 b110 b111
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b220 : ¬ v 220 := u3x1 h.g46.c6519 (neg2 b271) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  exact u5x5 (d17318 v h) (neg2 b77) b32 (neg2 b256) b254 b255

theorem d21694 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 118 ∨ v 34 ∨ v 136 ∨ v 45 ∨ ¬ v 41 ∨ ¬ v 80 ∨ v 10 ∨ v 29 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u12x0 (d21693 v h) (neg2 b70) b118 b34 b136 b45 (neg2 b41) (neg2 b80) b10 b29 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u8x0 (d21596 v h) (neg2 b79) (neg2 b80) b42 (neg2 b41) b4 (neg2 b3) b26
  have b154 : v 154 := u7x6 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d21695 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 80 ∨ v 29 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b79 : ¬ v 79 := u5x3 h.g14.c1657 b26 b29 b70 (neg2 b80)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d21696 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 41 ∨ ¬ v 80 ∨ ¬ v 21 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b2 : v 2 := u3x0 (d19729 v h) b34 b189
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u4x0 (d19515 v h) b45 b9 b189
  have b118 : v 118 := u11x1 (d21694 v h) (neg2 b70) b34 b136 b45 (neg2 b41) (neg2 b80) b10 b29 (neg2 b3) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d21697 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u4x0 (d21622 v h) b189 b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b80 : v 80 := u4x0 (d21668 v h) b189 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b41 : v 41 := u4x0 (d21692 v h) b189 b20 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b34 : v 34 := u7x0 (d21696 v h) (neg2 b41) (neg2 b80) (neg2 b21) b189 (neg2 b3) (neg2 b17)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x2 (d19515 v h) b37 b45 b189
  have b2 : ¬ v 2 := u3x1 (d20390 v h) (neg2 b21) (neg2 b9)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g40.c5251 b10 b37 b45 b194 b230

theorem d21698 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 45 ∨ ¬ v 2 ∨ ¬ v 23 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g18.c2390 b44 b45 b78 b47 b80

theorem d21700 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 42 ∨ v 81 ∨ ¬ v 30 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b77 : v 77 := u6x0 (d21572 v h) (neg2 b23) b80 b34 (neg2 b2) b26
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b24 : v 24 := u16x8 (d21558 v h) (neg2 b42) b81 b194 b229 b158 b146 b101 b72 (neg2 b23) b80 (neg2 b79) b85 (neg2 b2) (neg2 b3) (neg2 b17)
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  exact u10x10 (d21535 v h) b16 b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85

theorem d21701 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 81 ∨ ¬ v 30 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 292 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b158 : v 158 := u13x0 (d21700 v h) (neg2 b42) b81 (neg2 b30) (neg2 b2) b34 (neg2 b23) (neg2 b79) b80 (neg2 b70) b85 (neg2 b3) (neg2 b17)
  have b89 : v 89 := u14x2 (d21544 v h) (neg2 b42) (neg2 b158) b250 b214 (neg2 b70) b31 (neg2 b23) b80 (neg2 b79) b154 (neg2 b2) b4 b26
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d21703 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 30 ∨ v 72 ∨ v 34 ∨ ¬ v 23 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  exact u5x5 h.g16.c1894 b34 (neg2 b81) b38 b39 b72

theorem d21704 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 29 ∨ v 34 ∨ v 107 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 41 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b77 : v 77 := u6x0 (d21572 v h) (neg2 b23) b80 b34 (neg2 b2) b26
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b81 : ¬ v 81 := u6x0 (d21703 v h) (neg2 b30) b72 b34 (neg2 b23) (neg2 b17)
  have b42 : ¬ v 42 := u20x0 (d21701 v h) b81 (neg2 b30) (neg2 b2) b34 (neg2 b23) (neg2 b79) b80 (neg2 b70) b321 b349 b377 b293 b376 b348 b320 b292 b85 (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b88 : v 88 := u6x0 (d20301 v h) b13 b170 b86 (neg2 b189) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b27 : ¬ v 27 := u15x0 (d21647 v h) (neg2 b88) b230 b194 b226 b190 (neg2 b30) b42 b118 (neg2 b70) b192 b120 b228 b4 (neg2 b3)
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b16 : v 16 := u9x0 (d21646 v h) (neg2 b46) b122 b230 b194 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)
  have b106 : v 106 := u4x0 (d17357 v h) b107 (neg2 b77) b27
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u5x2 (d17158 v h) (neg2 b77) b32 b147 b146
  exact u10x10 (d21640 v h) (neg2 b74) b148 b24 b32 b184 (neg2 b77) (neg2 b70) (neg2 b79) (neg2 b3) (neg2 b17)

theorem d21705 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 34 ∨ v 107 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 41 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b2 : ¬ v 2 := u11x0 (d21704 v h) b29 b34 b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b41 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b53 : v 53 := u5x1 h.g19.c2472 b49 b66 b55 b68
  have b42 : ¬ v 42 := u3x0 (d20388 v h) (neg2 b47) (neg2 b23)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b16 : v 16 := u15x0 (d21539 v h) b219 b122 (neg2 b88) (neg2 b46) b42 b89 (neg2 b30) (neg2 b70) b14 b80 (neg2 b79) b376 (neg2 b3) (neg2 b17)
  have b56 : v 56 := u5x1 (d17003 v h) (neg2 b256) (neg2 b90) b324 b323
  exact u4x4 h.g4.c333 (neg2 b10) (neg2 b16) (neg2 b53) (neg2 b56)

theorem d21707 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 42 ∨ v 341 ∨ ¬ v 77 ∨ v 28 ∨ v 34 ∨ v 178 ∨ v 31 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b343 : ¬ v 343 := u3x0 h.g52.c7110 (neg2 b194) b26
  have b240 : v 240 := u5x4 h.g36.c4603 b26 b34 b42 (neg2 b194)
  have b193 : v 193 := u6x5 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192
  have b342 : v 342 := u6x4 (d17029 v h) (neg2 b240) b28 (neg2 b79) b341 b343
  have b88 : ¬ v 88 := u3x1 h.g28.c3720 (neg2 b193) b42
  have b180 : v 180 := u2x1 h.g52.c7100 (neg2 b342)
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  exact u5x5 (d17203 v h) (neg2 b77) b31 (neg2 b180) b178 b179

theorem d21708 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ v 107 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 41 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b10 : ¬ v 10 := u10x0 (d21705 v h) b34 b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b41 b20 (neg2 b17)
  have b8 : v 8 := u5x0 h.g12.c1252 b10 b78 b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b77 : v 77 := u6x0 (d21572 v h) (neg2 b23) b80 b34 (neg2 b2) b26
  have b29 : v 29 := u11x1 (d21704 v h) (neg2 b2) b34 b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b41 b20 (neg2 b17)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b81 : ¬ v 81 := u6x0 (d21703 v h) (neg2 b30) b72 b34 (neg2 b23) (neg2 b17)
  have b42 : ¬ v 42 := u20x0 (d21701 v h) b81 (neg2 b30) (neg2 b2) b34 (neg2 b23) (neg2 b79) b80 (neg2 b70) b321 b349 b377 b293 b376 b348 b320 b292 b85 (neg2 b3) (neg2 b17)
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b194 : ¬ v 194 := u12x0 (d21707 v h) b42 b341 (neg2 b77) b28 b34 b178 b31 (neg2 b79) (neg2 b70) b4 b26
  have b122 : v 122 := u6x4 (d21619 v h) (neg2 b30) (neg2 b29) b194 b230 (neg2 b3)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d21709 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 83 ∨ ¬ v 53 ∨ v 55 ∨ v 68 ∨ v 66 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b33 : ¬ v 33 := u7x5 (d12514 v h) b78 (neg2 b3) (neg2 b17) (neg2 b83) b80 b77
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  exact u4x4 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b52) (neg2 b53)

theorem d21710 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 107 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 41 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b10 : ¬ v 10 := u10x0 (d21705 v h) b34 b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b41 b20 (neg2 b17)
  have b8 : v 8 := u5x0 h.g12.c1252 b10 b78 b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b2 : ¬ v 2 := u10x0 (d21708 v h) b34 b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b41 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b53 : v 53 := u5x1 h.g19.c2472 b49 b66 b55 b68
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b77 : v 77 := u9x0 (d21709 v h) (neg2 b83) (neg2 b53) b55 b68 b66 b80 (neg2 b3) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b144 : ¬ v 144 := u5x2 (d17147 v h) (neg2 b77) b31 b142 b143
  have b29 : ¬ v 29 := u6x1 (d21619 v h) (neg2 b30) b194 b230 b122 (neg2 b3)
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  have b343 : v 343 := u6x5 (d17031 v h) (neg2 b244) b29 (neg2 b79) b341 b342
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b204 : ¬ v 204 := u3x1 h.g52.c7112 (neg2 b343) b28
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d21711 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ v 107 ∨ ¬ v 23 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 70 ∨ v 154 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 376 ∨ v 348 ∨ v 292 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b77 : v 77 := u5x1 h.g16.c2011 b36 b78 b39 b80
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b42 : ¬ v 42 := u11x0 (d21549 v h) b180 b143 (neg2 b88) b250 b214 b142 b31 (neg2 b23) b80 (neg2 b2)
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b106 : v 106 := u10x0 (d21583 v h) b194 b230 b122 (neg2 b30) (neg2 b77) b107 (neg2 b34) (neg2 b2) (neg2 b3)
  have b16 : v 16 := u9x0 (d21646 v h) (neg2 b46) b122 b230 b194 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  exact u5x5 (d17318 v h) (neg2 b77) b32 (neg2 b256) b254 b255

theorem d21712 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 6 ∨ v 27 ∨ ¬ v 37 ∨ ¬ v 45 ∨ ¬ v 88 ∨ ¬ v 8 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 292 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b44 : ¬ v 44 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b45)
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  exact u5x5 h.g38.c4844 b27 b35 b43 b204 b240

theorem d21713 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b34 : v 34 := u9x0 (d21710 v h) b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b41 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b2 : ¬ v 2 := u16x0 (d21711 v h) (neg2 b34) b107 (neg2 b23) (neg2 b79) b80 (neg2 b70) b154 b349 b377 b293 b376 b348 b292 (neg2 b3) (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b69 : v 69 := u9x0 (d21605 v h) (neg2 b23) (neg2 b79) b112 b41 (neg2 b34) b2 (neg2 b3) (neg2 b17)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b30 : v 30 := u22x0 (d21608 v h) (neg2 b8) (neg2 b47) b194 b230 b165 (neg2 b37) b68 (neg2 b88) b72 b39 b31 b75 (neg2 b79) b80 b41 b81 (neg2 b70) b66 b122 b20 (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b29 : ¬ v 29 := u6x1 (d21619 v h) (neg2 b30) b194 b230 b122 (neg2 b3)
  have b27 : ¬ v 27 := u15x0 (d21647 v h) (neg2 b88) b230 b194 b226 b190 (neg2 b30) b42 b118 (neg2 b70) b192 b120 b228 b4 (neg2 b3)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b6 : v 6 := u15x0 (d21639 v h) (neg2 b69) (neg2 b46) b226 b190 b118 (neg2 b30) (neg2 b88) b42 (neg2 b70) b192 b120 b228 (neg2 b79) b4
  have b10 : ¬ v 10 := u16x0 (d21712 v h) (neg2 b6) b27 (neg2 b37) (neg2 b45) (neg2 b88) (neg2 b8) b321 b349 b377 b293 b376 b348 b320 b292 b20
  have b76 : ¬ v 76 := u7x0 (d19261 v h) b242 b10 b21 b170 b275 (neg2 b70)
  have b243 : v 243 := u5x3 (d17289 v h) b10 (neg2 b70) (neg2 b244) b242
  have b57 : ¬ v 57 := u12x0 (d21612 v h) (neg2 b6) b76 (neg2 b30) (neg2 b8) b120 b156 b75 b112 b2 b20 (neg2 b17)
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b63 : ¬ v 63 := u3x2 (d20418 v h) (neg2 b58) (neg2 b23)
  exact u5x5 h.g20.c2797 b57 b61 b66 b63 b68

theorem d21714 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 24 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b77 : v 77 := u5x1 h.g18.c2332 b44 b78 b79 b48
  have b158 : ¬ v 158 := u10x0 (d21516 v h) b48 b218 b254 (neg2 b70) b15 (neg2 b80) b154 b4 b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b8 : ¬ v 8 := u11x1 (d21523 v h) (neg2 b42) b118 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) (neg2 b3) (neg2 b17)
  have b49 : v 49 := u15x1 (d21518 v h) (neg2 b42) b182 b218 b254 b82 b101 b118 (neg2 b24) (neg2 b80) b79 b41 (neg2 b2) b4 (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

end Cached8101.EightSquare
