import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup25

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15740 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u9x0 (d15729 v h) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : v 72 := u9x0 (d15737 v h) b69 (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b43 : v 43 := u16x0 (d15739 v h) (neg2 b72) b155 b119 b160 b196 b124 b106 b74 (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b25) b81 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b5 : v 5 := u16x0 (d15735 v h) b42 b155 b119 b160 b196 b106 (neg2 b26) b19 b378 b376 b85 (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b14 : v 14 := u5x0 h.g43.c5847 b122 b47 b194 b230
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  have b283 : ¬ v 283 := u3x0 h.g47.c6617 (neg2 b216) b23
  have b235 : v 235 := u5x4 h.g43.c5967 b23 b39 b163 (neg2 b216)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6622 (neg2 b284) (neg2 b235) b19

theorem d15741 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 233 ∨ v 125 ∨ v 87 ∨ v 101 ∨ v 124 ∨ v 18 ∨ v 199 ∨ v 43 ∨ v 231 ∨ v 85 ∨ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d15742 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 42 ∨ v 23 ∨ ¬ v 14 ∨ v 76 ∨ v 161 ∨ v 233 ∨ ¬ v 70 ∨ v 18 ∨ v 199 ∨ v 43 ∨ v 231 ∨ v 156 ∨ v 85 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b235 : v 235 := u5x4 h.g43.c5928 b23 b127 b47 b199
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  exact u3x3 h.g31.c3985 (neg2 b234) (neg2 b88) b43

theorem d15743 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 78 ∨ ¬ v 70 ∨ v 18 ∨ v 199 ∨ v 43 ∨ ¬ v 69 ∨ v 156 ∨ v 120 ∨ v 19 ∨ ¬ v 27 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b42 : v 42 := u12x0 (d15741 v h) b233 b125 b87 b101 b124 b18 b199 b43 b231 b85 b123
  have b5 : v 5 := u15x0 (d15742 v h) (neg2 b42) b23 (neg2 b14) b76 b161 b233 (neg2 b70) b18 b199 b43 b231 b156 b85 (neg2 b225)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b162 : v 162 := u11x5 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b234 b198 (neg2 b69) b19 b6
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : v 163 := u5x2 h.g35.c4447 b18 b127 b199 b235
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b132 : v 132 := u10x9 (d12969 v h) b8 (neg2 b70) b167 b239 b204 b166 b238 b236 b164
  exact u3x3 h.g45.c6433 (neg2 b261) (neg2 b132) b8

theorem d15744 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 4 ∨ ¬ v 42 ∨ ¬ v 14 ∨ v 78 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d15745 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 18 ∨ v 43 ∨ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b42 : v 42 := u12x0 (d15741 v h) b233 b125 b87 b101 b124 b18 b199 b43 b231 b85 b123
  have b5 : v 5 := u15x0 (d15742 v h) (neg2 b42) b23 (neg2 b14) b76 b161 b233 (neg2 b70) b18 b199 b43 b231 b156 b85 (neg2 b225)
  have b4 : v 4 := u23x0 (d15743 v h) b78 (neg2 b70) b18 b199 b43 (neg2 b69) b156 b120 b19 (neg2 b27) b378 b322 b350 b376 b348 b320 b85 (neg2 b3) (neg2 b79) b80 b81 (neg2 b225)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b10 : ¬ v 10 := u4x1 h.g3.c290 (neg2 b4) (neg2 b42) (neg2 b45)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b77 : ¬ v 77 := u8x4 (d12305 v h) b72 b31 b18 b26 (neg2 b75) (neg2 b73) (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g5.c439 (neg2 b20) (neg2 b44) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b68 : ¬ v 68 := u8x0 (d15258 v h) b205 b241 b169 b170 b242 b206 b9
  have b2 : ¬ v 2 := u7x0 (d15744 v h) (neg2 b44) (neg2 b4) (neg2 b42) (neg2 b14) b78 b80
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d15746 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 43 ∨ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b70 : ¬ v 70 := u13x0 (d15745 v h) b18 b43 b72 (neg2 b69) b26 (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : v 163 := u5x2 h.g35.c4447 b18 b127 b199 b235
  have b162 : v 162 := u12x7 (d11734 v h) (neg2 b69) b235 b197 b161 b125 b198 b126 b160 b124 b196 b6
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d15747 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 87 ∨ v 101 ∨ v 227 ∨ v 119 ∨ v 226 ∨ v 43 ∨ v 120 ∨ v 228 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d15749 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 125 ∨ v 155 ∨ v 124 ∨ v 267 ∨ v 43 ∨ v 156 ∨ v 154 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d15750 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 47 ∨ v 235 ∨ v 127 ∨ ¬ v 42 ∨ v 78 ∨ ¬ v 18 ∨ v 199 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d15751 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 18 ∨ v 199 ∨ v 43 ∨ ¬ v 69 ∨ v 156 ∨ v 120 ∨ v 228 ∨ v 26 ∨ v 19 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 3 ∨ v 80 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b42 : v 42 := u14x0 (d15747 v h) b87 b101 b227 b119 b226 b43 b120 b228 b378 b376 b85 b118 b6
  have b261 : v 261 := u10x0 (d15749 v h) b125 b155 b124 b267 b43 b156 b154 b123 b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b2 : ¬ v 2 := u9x0 (d15750 v h) (neg2 b47) b235 b127 (neg2 b42) b78 (neg2 b18) b199 b80
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d15752 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 220 ∨ v 121 ∨ v 224 ∨ v 160 ∨ ¬ v 106 ∨ v 10 ∨ v 21 ∨ ¬ v 29 ∨ v 267 ∨ v 120 ∨ ¬ v 27 ∨ v 41 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b40 : v 40 := u5x4 h.g15.c1827 b33 b37 (neg2 b82) b67
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b5 : ¬ v 5 := u4x0 h.g1.c102 (neg2 b15) (neg2 b35) (neg2 b40)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  exact u3x3 h.g26.c3516 (neg2 b162) (neg2 b68) b5

theorem d15753 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 42 ∨ v 124 ∨ v 160 ∨ ¬ v 106 ∨ v 10 ∨ v 21 ∨ ¬ v 29 ∨ v 70 ∨ v 43 ∨ v 72 ∨ v 120 ∨ ¬ v 27 ∨ v 41 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b265 : v 265 := u15x0 (d15752 v h) (neg2 b220) b121 b224 b160 (neg2 b106) b10 b21 (neg2 b29) b267 b120 (neg2 b27) b41 b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b59 : v 59 := u5x4 h.g37.c4738 b6 (neg2 b127) b43 b194
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  exact u5x5 h.g20.c2872 b58 b61 b70 b71 b72

theorem d15754 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 86 ∨ ¬ v 74 ∨ v 10 ∨ v 21 ∨ ¬ v 2 ∨ v 77 ∨ ¬ v 18 ∨ v 156 ∨ v 41 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b270 : v 270 := u5x4 (d12747 v h) b276 b274 b7 (neg2 b261)
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d15755 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 220 ∨ ¬ v 42 ∨ v 224 ∨ v 160 ∨ ¬ v 106 ∨ v 10 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 18 ∨ v 267 ∨ v 120 ∨ ¬ v 27 ∨ v 41 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b121 : v 121 := u15x2 (d15752 v h) b265 (neg2 b220) b224 b160 (neg2 b106) b10 b21 (neg2 b29) b267 b120 (neg2 b27) b41 b33 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b349 : ¬ v 349 := u3x0 h.g52.c7165 (neg2 b220) b48
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b37 : v 37 := u3x2 h.g55.c7370 (neg2 b374) (neg2 b208)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  exact u3x3 h.g26.c3520 (neg2 b162) (neg2 b84) b35

theorem d15756 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b18 : v 18 := u12x0 (d15746 v h) b43 b72 (neg2 b69) b26 (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b70 : ¬ v 70 := u17x0 (d15751 v h) (neg2 b18) b199 b43 (neg2 b69) b156 b120 b228 b26 b19 b378 b376 b85 (neg2 b3) b80 b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u5x1 h.g14.c1629 b26 b70 (neg2 b79) b72
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b88 : v 88 := u14x0 (d15754 v h) b86 (neg2 b74) b10 b21 (neg2 b2) b77 (neg2 b18) b156 b41 (neg2 b79) b80 (neg2 b25) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b42 : v 42 := u16x1 (d15753 v h) (neg2 b88) b124 b160 (neg2 b106) b10 b21 (neg2 b29) b70 b43 b72 b120 (neg2 b27) b41 b33 (neg2 b225)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b265 : v 265 := u17x0 (d15755 v h) (neg2 b220) (neg2 b42) b224 b160 (neg2 b106) b10 b21 (neg2 b2) (neg2 b29) (neg2 b18) b267 b120 (neg2 b27) b41 b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15757 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 199 ∨ v 194 ∨ v 121 ∨ v 42 ∨ v 161 ∨ v 233 ∨ v 101 ∨ v 160 ∨ v 18 ∨ v 231 ∨ v 120 ∨ v 159 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b230 : ¬ v 230 := u5x4 h.g35.c4466 b18 b127 b42 b199
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u5x1 h.g36.c4700 b6 (neg2 b163) b194 b230
  have b35 : v 35 := u5x1 h.g37.c4754 b6 (neg2 b163) b194 b230
  have b59 : v 59 := u3x2 h.g26.c3522 (neg2 b162) (neg2 b96)
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d15758 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 84 ∨ ¬ v 5 ∨ ¬ v 88 ∨ v 23 ∨ v 161 ∨ v 197 ∨ v 233 ∨ v 78 ∨ ¬ v 107 ∨ v 160 ∨ v 196 ∨ ¬ v 43 ∨ ¬ v 69 ∨ v 41 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b39 : v 39 := u11x0 (d12840 v h) b6 (neg2 b84) b35 (neg2 b69) b197 b161 b196 b160 b233 b23
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b223 : v 223 := u6x3 (d15332 v h) (neg2 b88) b33 b115 b41 (neg2 b225)
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b61 : ¬ v 61 := u4x3 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  exact u5x5 h.g21.c3037 b60 b61 b78 (neg2 b95) b80

theorem d15759 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 88 ∨ v 155 ∨ v 42 ∨ v 23 ∨ v 161 ∨ v 197 ∨ v 233 ∨ v 125 ∨ v 78 ∨ ¬ v 107 ∨ v 71 ∨ v 160 ∨ v 196 ∨ v 124 ∨ ¬ v 43 ∨ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b2 : ¬ v 2 := u19x0 (d15758 v h) (neg2 b34) (neg2 b84) (neg2 b5) (neg2 b88) b23 b161 b197 b233 b78 (neg2 b107) b160 b196 (neg2 b43) (neg2 b69) b41 b80 b33 (neg2 b225)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b45 : v 45 := u5x1 h.g17.c2240 b42 b46 b71 b72
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15760 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 71 ∨ v 18 ∨ v 72 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b22 : v 22 := u5x2 h.g12.c1427 b18 b21 b71 b72
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d15761 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 199 ∨ v 10 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b261 : ¬ v 261 := u4x3 (d12763 v h) b276 b275 b5
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  exact u3x3 (d12729 v h) (neg2 b172) b10 b261

theorem d15762 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 220 ∨ ¬ v 70 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d15763 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 70 ∨ v 18 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b43 : v 43 := u10x0 (d15756 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b127 : ¬ v 127 := u25x0 (d15759 v h) (neg2 b88) b155 b42 b23 b161 b197 b233 b125 b78 (neg2 b107) b71 b160 b196 b124 (neg2 b43) b72 (neg2 b69) b26 (neg2 b27) b41 (neg2 b79) b80 b33 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : v 199 := u15x1 (d15757 v h) b127 b194 b121 b42 b161 b233 b101 b160 b18 b231 b120 b159 b118 b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b24 : ¬ v 24 := u8x0 (d15762 v h) (neg2 b220) (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b49 : v 49 := u4x0 (d8179 v h) (neg2 b92) b380 (neg2 b225)
  have b51 : v 51 := u3x2 h.g26.c3521 (neg2 b162) (neg2 b92)
  exact u4x4 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49) (neg2 b51)

theorem d15764 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 339 ∨ v 267 ∨ ¬ v 42 ∨ v 10 ∨ v 23 ∨ v 76 ∨ ¬ v 75 ∨ v 74 ∨ v 18 ∨ ¬ v 43 ∨ v 19 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b252 : v 252 := u2x1 h.g51.c7083 (neg2 b340)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g43.c5929 b23 b127 b47 b199 (neg2 b252)

theorem d15765 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 42 ∨ v 76 ∨ ¬ v 70 ∨ v 18 ∨ ¬ v 43 ∨ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b24 : ¬ v 24 := u8x0 (d15762 v h) (neg2 b220) (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b339 : ¬ v 339 := u3x0 h.g51.c7082 (neg2 b220) b24
  have b127 : v 127 := u13x0 (d15764 v h) b339 b267 (neg2 b42) b10 b23 b76 (neg2 b75) b74 b18 (neg2 b43) b19 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15766 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 18 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b43 : v 43 := u10x0 (d15756 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b10 : ¬ v 10 := u8x0 (d15760 v h) b71 b18 b72 b26 (neg2 b3) (neg2 b25) (neg2 b17)
  have b42 : v 42 := u12x0 (d15763 v h) (neg2 b70) b18 b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b377 : ¬ v 377 := u14x0 (d15765 v h) (neg2 b42) b76 (neg2 b70) b18 (neg2 b43) b72 (neg2 b69) b26 (neg2 b27) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b155 : v 155 := u7x2 (d15213 v h) b88 b156 b160 b161 b18 b85
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b212 : v 212 := u2x1 h.g50.c6926 (neg2 b321)
  have b216 : ¬ v 216 := u3x1 h.g50.c6932 (neg2 b321) b47
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b127 : v 127 := u13x0 (d15764 v h) b339 b267 (neg2 b42) b10 b23 b76 (neg2 b75) b74 b18 (neg2 b43) b19 (neg2 b225)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d15767 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : v 43 := u10x0 (d15756 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : ¬ v 70 := u11x0 (d15766 v h) b18 b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b243 : ¬ v 243 := u3x0 h.g32.c4043 (neg2 b88) b45
  have b135 : ¬ v 135 := u3x0 h.g24.c3346 (neg2 b88) b45
  have b208 : ¬ v 208 := u3x1 h.g55.c7395 (neg2 b377) b45
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b172 : v 172 := u4x1 h.g39.c5097 b136 b208 b244
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b265 : v 265 := u4x1 (d10770 v h) (neg2 b172) b21 b10
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d15768 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 42 ∨ v 161 ∨ v 155 ∨ v 227 ∨ v 119 ∨ ¬ v 70 ∨ v 226 ∨ ¬ v 69 ∨ v 26 ∨ v 159 ∨ v 154 ∨ v 378 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b24 : ¬ v 24 := u8x0 (d15762 v h) (neg2 b220) (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b17)
  have b163 : ¬ v 163 := u5x2 h.g36.c4700 b6 b122 b194 b230
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d15769 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b18 : v 18 := u10x0 (d15767 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b43 : v 43 := u10x0 (d15756 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : v 265 := u19x0 (d15768 v h) b42 b161 b155 b227 b119 (neg2 b70) b226 (neg2 b69) b26 b159 b154 b378 b376 (neg2 b3) (neg2 b79) (neg2 b25) b118 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b88 : ¬ v 88 := u25x1 (d15759 v h) (neg2 b127) b155 b42 b23 b161 b197 b233 b125 b78 (neg2 b107) b71 b160 b196 b124 (neg2 b43) b72 (neg2 b69) b26 (neg2 b27) b41 (neg2 b79) b80 b33 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d15770 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 42 ∨ v 161 ∨ v 197 ∨ v 155 ∨ v 119 ∨ ¬ v 70 ∨ ¬ v 43 ∨ ¬ v 69 ∨ v 26 ∨ v 159 ∨ v 154 ∨ v 378 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b24 : ¬ v 24 := u8x0 (d15762 v h) (neg2 b220) (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b35 : v 35 := u7x1 (d12483 v h) (neg2 b84) b197 b161 b160 b196 b5
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u3x2 h.g55.c7370 (neg2 b374) (neg2 b208)
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15771 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u10x0 (d15767 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b43 : v 43 := u10x0 (d15756 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b42 : v 42 := u11x0 (d15769 v h) (neg2 b70) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b265 : v 265 := u19x0 (d15770 v h) (neg2 b42) b161 b197 b155 b119 (neg2 b70) (neg2 b43) (neg2 b69) b26 b159 b154 b378 b376 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15772 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 161 ∨ v 160 ∨ v 45 ∨ v 10 ∨ v 21 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  exact u3x3 h.g55.c7395 (neg2 b377) (neg2 b208) b45

theorem d15773 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 160 ∨ v 45 ∨ v 10 ∨ v 21 ∨ v 70 ∨ v 72 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u5x3 h.g17.c2222 b42 b45 b70 b72
  have b87 : ¬ v 87 := u5x3 h.g17.c2225 b42 b45 b70 b72
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b265 : v 265 := u8x0 (d15772 v h) b161 b160 b45 b10 b21 b41 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b377 : ¬ v 377 := u3x0 h.g55.c7395 (neg2 b208) b45
  have b321 : ¬ v 321 := u3x0 h.g50.c6931 (neg2 b208) b45
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15774 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b43 : v 43 := u10x0 (d15756 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b70 : ¬ v 70 := u10x0 (d15771 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b42 : v 42 := u9x0 (d15773 v h) b160 b45 b10 b21 b70 b72 b41 (neg2 b225)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b235 : v 235 := u5x4 h.g40.c5278 b21 b127 b45 b199
  have b161 : v 161 := u8x1 (d15772 v h) b265 b160 b45 b10 b21 b41 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g16.c1897 b34 b37 b70 b71 b72

theorem d15775 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 42 ∨ v 43 ∨ v 30 ∨ ¬ v 12 ∨ v 160 ∨ ¬ v 106 ∨ v 77 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b18 : v 18 := u5x0 h.g35.c4465 b127 b42 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b78 : ¬ v 78 := u3x1 h.g23.c3238 (neg2 b119) b26
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b318 : v 318 := u4x2 h.g50.c6917 (neg2 b82) b317 b319
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b212 : v 212 := u2x1 h.g49.c6901 (neg2 b318)
  have b39 : v 39 := u3x2 h.g49.c6907 (neg2 b318) (neg2 b216)
  have b8 : ¬ v 8 := u4x0 h.g3.c300 (neg2 b12) (neg2 b44) (neg2 b46)
  have b343 : ¬ v 343 := u3x0 h.g52.c7114 (neg2 b212) b30
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b14 : v 14 := u5x3 h.g11.c1226 b8 (neg2 b69) b78 (neg2 b72)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  have b47 : ¬ v 47 := u4x3 h.g3.c306 (neg2 b12) (neg2 b14) (neg2 b46)
  have b252 : ¬ v 252 := u5x4 h.g43.c6013 b31 b132 b47 (neg2 b216)
  exact u2x2 h.g52.c7116 (neg2 b344) b252

theorem d15776 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 30 ∨ v 75 ∨ v 124 ∨ v 160 ∨ v 70 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b127 : v 127 := u18x0 (d15775 v h) b42 b43 b30 (neg2 b12) b160 (neg2 b106) b77 (neg2 b72) (neg2 b69) b26 (neg2 b27) b41 (neg2 b3) (neg2 b79) b80 b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b45 : v 45 := u5x1 h.g17.c2223 b42 b70 b71 (neg2 b88)
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b68 : ¬ v 68 := u5x4 (d12533 v h) b11 b210 b174 b246
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b46 : v 46 := u5x2 h.g18.c2268 b43 b73 b75 (neg2 b88)
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d15777 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 42 ∨ v 199 ∨ v 43 ∨ ¬ v 12 ∨ v 160 ∨ ¬ v 74 ∨ v 77 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 120 ∨ v 26 ∨ v 159 ∨ ¬ v 3 ∨ v 80 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c291 (neg2 b12) (neg2 b42) (neg2 b46)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b18 : v 18 := u3x2 h.g23.c3237 (neg2 b119) (neg2 b74)
  have b78 : ¬ v 78 := u3x1 h.g23.c3238 (neg2 b119) b26
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b8 : ¬ v 8 := u4x0 h.g3.c300 (neg2 b12) (neg2 b44) (neg2 b46)
  have b20 : ¬ v 20 := u4x1 h.g5.c429 (neg2 b18) (neg2 b42) (neg2 b44)
  exact u9x9 (d15467 v h) b80 b20 b78 (neg2 b74) (neg2 b69) b8 b77 (neg2 b3) (neg2 b17)

theorem d15778 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 30 ∨ v 75 ∨ v 124 ∨ v 160 ∨ v 70 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b42 : v 42 := u17x0 (d15776 v h) b43 b30 b75 b124 b160 b70 (neg2 b72) (neg2 b69) b26 (neg2 b27) b41 (neg2 b3) (neg2 b79) b80 b33 (neg2 b225)
  have b127 : v 127 := u17x0 (d15777 v h) (neg2 b42) b199 b43 (neg2 b12) b160 (neg2 b74) b77 (neg2 b72) (neg2 b69) b120 b26 b159 (neg2 b3) b80 b118 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b42)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d15779 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 119 ∨ v 265 ∨ v 42 ∨ ¬ v 43 ∨ v 196 ∨ v 160 ∨ v 70 ∨ v 162 ∨ v 198 ∨ v 195 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b29 : v 29 := u5x1 h.g14.c1658 b26 b70 (neg2 b79) b32
  have b45 : v 45 := u5x1 h.g17.c2223 b42 b70 b71 (neg2 b88)
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15780 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 265 ∨ v 42 ∨ ¬ v 43 ∨ v 174 ∨ v 246 ∨ v 210 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 106 ∨ v 70 ∨ ¬ v 72 ∨ v 195 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b88 : ¬ v 88 := u18x0 (d15779 v h) b119 b265 b42 (neg2 b43) b196 b160 b70 b162 b198 b195 b26 (neg2 b27) b41 (neg2 b79) (neg2 b25) b118 (neg2 b225)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b161 : v 161 := u7x4 (d15213 v h) b88 b156 b155 b160 b18 b85
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b4 : v 4 := u3x2 h.g23.c3252 (neg2 b121) (neg2 b72)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b5 : v 5 := u5x0 h.g9.c885 b73 b11 b75 b76
  have b38 : v 38 := u6x5 (d11494 v h) b11 b210 b174 b246 (neg2 b84)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b58 : v 58 := u5x4 h.g36.c4608 b26 b34 b42 b50
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d15781 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 157 ∨ v 265 ∨ v 42 ∨ ¬ v 43 ∨ v 196 ∨ v 160 ∨ v 70 ∨ v 162 ∨ v 198 ∨ v 195 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b119 : v 119 := u18x1 (d15779 v h) (neg2 b88) b265 b42 (neg2 b43) b196 b160 b70 b162 b198 b195 b26 (neg2 b27) b41 (neg2 b79) (neg2 b25) b118 (neg2 b225)
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b86 : ¬ v 86 := u3x1 h.g23.c3239 (neg2 b119) b42
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d15782 (v : Nat → Prop) (h : Inputs v) : v 161 ∨ v 88 ∨ v 265 ∨ v 22 ∨ v 160 ∨ v 162 ∨ v 156 ∨ v 159 ∨ v 154 ∨ v 322 ∨ v 320 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : ¬ v 161 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b155 : v 155 := u8x1 (d11105 v h) b88 b265 b156 b161 b160 b159 b154
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  exact u2x2 h.g50.c6926 (neg2 b321) b212

theorem d15783 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 157 ∨ v 265 ∨ v 22 ∨ v 156 ∨ v 154 ∨ v 322 ∨ v 320 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  exact u2x2 h.g50.c6926 (neg2 b321) b212

theorem d15784 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 42 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b72 : v 72 := u9x0 (d15774 v h) (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b43 : v 43 := u16x0 (d15778 v h) b30 b75 b124 b160 b70 (neg2 b72) (neg2 b69) b26 (neg2 b27) b41 (neg2 b3) (neg2 b79) b80 b33 (neg2 b225)
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b18 : v 18 := u20x0 (d15780 v h) b265 b42 (neg2 b43) b174 b246 b210 (neg2 b12) b75 (neg2 b106) b70 (neg2 b72) b195 b26 (neg2 b27) b41 (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b88 : ¬ v 88 := u18x0 (d15781 v h) b157 b265 b42 (neg2 b43) b196 b160 b70 b162 b198 b195 b26 (neg2 b27) b41 (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b161 : v 161 := u11x0 (d15782 v h) b88 b265 b22 b160 b162 b156 b159 b154 b322 b320
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b261 : v 261 := u9x0 (d15783 v h) b157 b265 b22 b156 b154 b322 b320 b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b86 : ¬ v 86 := u3x1 h.g23.c3239 (neg2 b119) b42
  have b78 : ¬ v 78 := u3x1 h.g23.c3238 (neg2 b119) b26
  have b318 : v 318 := u4x2 h.g50.c6917 (neg2 b82) b317 b319
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b212 : v 212 := u2x1 h.g49.c6901 (neg2 b318)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b271 : ¬ v 271 := u3x0 h.g46.c6517 (neg2 b212) b30
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d15785 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 71 ∨ ¬ v 158 ∨ ¬ v 5 ∨ v 42 ∨ ¬ v 43 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 74 ∨ v 70 ∨ ¬ v 72 ∨ v 26 ∨ ¬ v 27 ∨ v 154 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b45 : v 45 := u5x1 h.g17.c2223 b42 b70 b71 (neg2 b88)
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b32 : v 32 := u5x4 h.g14.c1658 b26 b29 b70 (neg2 b79)
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  exact u5x5 h.g19.c2594 b51 b73 b54 b75 b56

theorem d15786 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b72 : v 72 := u9x0 (d15774 v h) (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b43 : v 43 := u16x0 (d15778 v h) b30 b75 b124 b160 b70 (neg2 b72) (neg2 b69) b26 (neg2 b27) b41 (neg2 b3) (neg2 b79) b80 b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : v 265 := u10x0 (d15784 v h) b42 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b18 : v 18 := u18x0 (d15785 v h) b71 (neg2 b158) (neg2 b5) b42 (neg2 b43) (neg2 b12) b75 (neg2 b74) b70 (neg2 b72) b26 (neg2 b27) b154 (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b119 : ¬ v 119 := u3x0 h.g23.c3239 (neg2 b86) b42
  have b227 : ¬ v 227 := u3x0 h.g31.c3936 (neg2 b86) b42
  have b191 : ¬ v 191 := u3x0 h.g28.c3704 (neg2 b86) b42
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b32 : v 32 := u5x4 h.g14.c1658 b26 b29 b70 (neg2 b79)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d15787 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 73 ∨ v 18 ∨ ¬ v 42 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 2 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  exact u7x7 (d10785 v h) (neg2 b42) (neg2 b12) b75 (neg2 b4) b73 (neg2 b2) b76

theorem d15788 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 265 ∨ ¬ v 42 ∨ v 22 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 74 ∨ ¬ v 101 ∨ ¬ v 72 ∨ v 156 ∨ v 120 ∨ v 154 ∨ v 322 ∨ v 320 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b157 : ¬ v 157 := u8x0 (d15787 v h) b73 b18 (neg2 b42) (neg2 b12) b75 (neg2 b2) (neg2 b72)
  have b261 : v 261 := u9x0 (d15783 v h) b157 b265 b22 b156 b154 b322 b320 b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b4 : v 4 := u3x2 h.g23.c3252 (neg2 b121) (neg2 b72)
  exact u7x7 (d10785 v h) (neg2 b42) (neg2 b12) b75 (neg2 b4) b73 (neg2 b2) b76

theorem d15789 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b72 : v 72 := u9x0 (d15774 v h) (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b43 : v 43 := u16x0 (d15778 v h) b30 b75 b124 b160 b70 (neg2 b72) (neg2 b69) b26 (neg2 b27) b41 (neg2 b3) (neg2 b79) b80 b33 (neg2 b225)
  have b42 : v 42 := u9x0 (d15786 v h) (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : v 18 := u16x0 (d15788 v h) b265 (neg2 b42) b22 (neg2 b12) b75 (neg2 b74) (neg2 b101) (neg2 b72) b156 b120 b154 b322 b320 b118 b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b261 : v 261 := u9x0 (d15783 v h) b157 b265 b22 b156 b154 b322 b320 b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b318 : v 318 := u4x2 h.g50.c6917 (neg2 b82) b317 b319
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b37 : v 37 := u3x2 h.g49.c6906 (neg2 b318) (neg2 b208)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15790 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 42 ∨ v 127 ∨ v 12 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 120 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b199 : v 199 := u15x1 (d15757 v h) b127 b194 b121 b42 b161 b233 b101 b160 b18 b231 b120 b159 b118 b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d15791 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 119 ∨ v 42 ∨ v 265 ∨ v 22 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 120 ∨ ¬ v 27 ∨ v 41 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : v 161 := u11x0 (d15782 v h) b88 b265 b22 b160 b162 b156 b159 b154 b322 b320
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b5 : v 5 := u6x5 (d8155 v h) (neg2 b70) b6 b162 b43 (neg2 b163)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b35 : v 35 := u5x1 h.g37.c4747 b6 b158 b194 b59
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d15792 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 127 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 120 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b18 : v 18 := u15x0 (d15790 v h) b42 b127 b12 (neg2 b30) b72 b69 b156 b120 b26 (neg2 b27) b41 (neg2 b25) b118 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b43 : v 43 := u14x0 (d15791 v h) b119 b42 b265 b22 (neg2 b30) b72 b69 b156 b120 (neg2 b27) b41 b33 (neg2 b225)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u8x8 (d14522 v h) (neg2 b73) b176 b12 b247 b139 b211 b22 (neg2 b71)

theorem d15793 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 10 ∨ v 76 ∨ v 11 ∨ v 174 ∨ v 246 ∨ v 210 ∨ v 161 ∨ v 125 ∨ v 75 ∨ v 74 ∨ ¬ v 42 ∨ v 265 ∨ ¬ v 30 ∨ ¬ v 70 ∨ v 156 ∨ v 120 ∨ ¬ v 27 ∨ v 41 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b4 : ¬ v 4 := u4x0 h.g3.c290 (neg2 b10) (neg2 b42) (neg2 b45)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u10x0 (d15749 v h) b125 b155 b124 b267 b43 b156 b154 b123 b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b38 : v 38 := u6x5 (d11494 v h) b11 b210 b174 b246 (neg2 b84)
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d15794 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 42 ∨ v 265 ∨ v 12 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 120 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : ¬ v 75 := u5x3 h.g12.c1376 b18 b69 b22 b72
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b43 : v 43 := u21x0 (d15793 v h) (neg2 b10) b76 b11 b174 b246 b210 b161 b125 b75 b74 (neg2 b42) b265 (neg2 b30) (neg2 b70) b156 b120 (neg2 b27) b41 b81 (neg2 b225)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : v 194 := u6x3 (d13966 v h) b46 b273 b12 b11 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6547 (neg2 b275) (neg2 b194) b2

theorem d15795 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 84 ∨ ¬ v 2 ∨ v 12 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b175 : ¬ v 175 := u3x0 h.g27.c3603 (neg2 b84) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d15796 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 224 ∨ ¬ v 84 ∨ v 43 ∨ ¬ v 18 ∨ ¬ v 42 ∨ v 127 ∨ v 327 ∨ v 12 ∨ ¬ v 30 ∨ v 72 ∨ v 78 ∨ v 69 ∨ v 19 ∨ ¬ v 27 ∨ v 41 ∨ v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b35 : ¬ v 35 := u9x0 (d15795 v h) (neg2 b5) (neg2 b84) (neg2 b2) b12 (neg2 b30) b72 b69 (neg2 b27)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b47 : ¬ v 47 := u9x1 (d15750 v h) (neg2 b2) b235 b127 (neg2 b42) b78 (neg2 b18) b199 b80
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b58)
  exact u3x3 h.g50.c6990 (neg2 b328) (neg2 b216) b63

theorem d15797 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 155 ∨ v 119 ∨ ¬ v 18 ∨ ¬ v 42 ∨ v 127 ∨ v 22 ∨ v 12 ∨ ¬ v 30 ∨ v 72 ∨ v 78 ∨ v 69 ∨ v 156 ∨ v 120 ∨ v 19 ∨ ¬ v 27 ∨ v 41 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b105 : ¬ v 105 := u18x0 (d15796 v h) b224 (neg2 b84) b43 (neg2 b18) (neg2 b42) b127 b327 b12 (neg2 b30) b72 b78 b69 b19 (neg2 b27) b41 b80 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b5 : ¬ v 5 := u9x1 (d15795 v h) (neg2 b35) (neg2 b84) (neg2 b2) b12 (neg2 b30) b72 b69 (neg2 b27)
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u10x10 (d12852 v h) (neg2 b88) b195 b46 b43 b197 b233 b231 b196 b22 b38

theorem d15798 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 12 ∨ ¬ v 30 ∨ ¬ v 27 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : v 194 := u6x3 (d13966 v h) b46 b273 b12 b11 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6547 (neg2 b275) (neg2 b194) b2

theorem d15799 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 120 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b42 : v 42 := u14x0 (d15792 v h) b127 (neg2 b30) b72 b69 b156 b120 b26 (neg2 b27) b41 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b18 : v 18 := u15x0 (d15794 v h) (neg2 b42) b265 b12 (neg2 b30) b72 b69 b156 b120 b26 (neg2 b27) b41 (neg2 b25) b81 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b43 : v 43 := u20x0 (d15797 v h) b155 b119 (neg2 b18) (neg2 b42) b127 b22 b12 (neg2 b30) b72 b78 b69 b156 b120 b19 (neg2 b27) b41 b80 b33 (neg2 b225)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b5 : ¬ v 5 := u7x0 (d15798 v h) (neg2 b43) (neg2 b42) b12 (neg2 b30) (neg2 b27) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b212 : ¬ v 212 := u3x1 h.g55.c7396 (neg2 b377) b46
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d15800 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 88 ∨ ¬ v 127 ∨ v 176 ∨ v 12 ∨ ¬ v 30 ∨ v 124 ∨ ¬ v 27 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b43 : v 43 := u3x2 h.g24.c3288 (neg2 b126) (neg2 b88)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d15801 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 127 ∨ v 176 ∨ v 12 ∨ ¬ v 30 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 26 ∨ ¬ v 27 ∨ v 154 ∨ v 378 ∨ v 376 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b71 : ¬ v 71 := u10x0 (d15800 v h) (neg2 b88) (neg2 b127) b176 b12 (neg2 b30) b124 (neg2 b27) b123 b6
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  have b43 : ¬ v 43 := u4x2 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b46)
  have b59 : v 59 := u5x4 h.g37.c4738 b6 (neg2 b127) b43 b194
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g7.c604 (neg2 b27) (neg2 b30) (neg2 b59)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d15802 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 267 ∨ v 43 ∨ ¬ v 42 ∨ v 245 ∨ v 209 ∨ v 261 ∨ v 22 ∨ v 12 ∨ v 72 ∨ v 69 ∨ v 156 ∨ v 26 ∨ v 154 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : ¬ v 75 := u5x3 h.g12.c1376 b18 b69 b22 b72
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b76 : ¬ v 76 := u8x3 (d12046 v h) b22 b209 b245 b6 b12 (neg2 b71) b137
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b155 : v 155 := u10x2 (d15749 v h) b261 b125 b124 b267 b43 b156 b154 b123 b6
  have b4 : ¬ v 4 := u4x0 h.g3.c290 (neg2 b10) (neg2 b42) (neg2 b45)
  exact u3x3 h.g25.c3468 (neg2 b155) (neg2 b70) b4

theorem d15803 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u8x0 (d15789 v h) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b127 : v 127 := u14x0 (d15799 v h) (neg2 b30) b72 b69 b156 b120 b26 (neg2 b27) b41 (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b42 : v 42 := u15x0 (d15801 v h) (neg2 b127) b176 b12 (neg2 b30) b72 b69 b156 b26 (neg2 b27) b154 b378 b376 b123 b6
  have b43 : ¬ v 43 := u7x1 (d15798 v h) (neg2 b5) (neg2 b42) b12 (neg2 b30) (neg2 b27) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b18 : v 18 := u17x0 (d15802 v h) b267 b43 (neg2 b42) b245 b209 b261 b22 b12 b72 b69 b156 b26 b154 (neg2 b25) b81 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b125 : v 125 := u10x1 (d15749 v h) b261 b155 b124 b267 b43 b156 b154 b123 b6
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b58)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b359 : ¬ v 359 := u3x0 h.g53.c7247 (neg2 b212) b11
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d15804 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 265 ∨ ¬ v 72 ∨ ¬ v 70 ∨ v 26 ∨ v 19 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  exact u5x5 h.g26.c3556 (neg2 b168) b164 b165 b166 b167

theorem d15805 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 267 ∨ ¬ v 72 ∨ v 69 ∨ v 26 ∨ ¬ v 27 ∨ v 154 ∨ v 378 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1622 b26 b69 (neg2 b79) b32
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b71 : v 71 := u5x3 h.g17.c2187 b42 b69 b46 (neg2 b88)
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d15806 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 72 ∨ v 69 ∨ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b5 : v 5 := u6x0 (d15678 v h) b198 (neg2 b199) (neg2 b70) b19 b6
  have b42 : v 42 := u15x0 (d15805 v h) (neg2 b5) (neg2 b43) (neg2 b267) (neg2 b72) b69 b26 (neg2 b27) b154 b378 b376 (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d15807 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 87 ∨ v 199 ∨ v 43 ∨ ¬ v 10 ∨ ¬ v 127 ∨ ¬ v 72 ∨ v 101 ∨ v 156 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b235 : ¬ v 235 := u5x4 h.g37.c4737 b6 (neg2 b127) b43 b194
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b34 : v 34 := u5x1 h.g35.c4519 b18 b42 b199 b235
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d15808 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 74 ∨ v 18 ∨ ¬ v 42 ∨ v 161 ∨ v 43 ∨ ¬ v 10 ∨ v 75 ∨ ¬ v 158 ∨ ¬ v 72 ∨ v 160 ∨ v 156 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : ¬ v 155 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b45 : v 45 := u5x1 h.g18.c2304 b43 b74 b75 (neg2 b88)
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d15809 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 10 ∨ v 101 ∨ v 41 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b67 : v 67 := u7x1 (d15520 v h) (neg2 b155) b41 (neg2 b10) b101 b33 (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  exact u5x5 (d15299 v h) (neg2 b67) b222 b114 b33 (neg2 b225)

theorem d15810 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 155 ∨ v 75 ∨ ¬ v 125 ∨ ¬ v 127 ∨ ¬ v 72 ∨ v 101 ∨ v 156 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b42 : v 42 := u14x0 (d15807 v h) b87 b199 b43 (neg2 b10) (neg2 b127) (neg2 b72) b101 b156 b378 b376 b85 (neg2 b3) (neg2 b225)
  exact u13x13 (d15808 v h) b155 b74 b18 (neg2 b42) b161 b43 (neg2 b10) b75 (neg2 b158) (neg2 b72) b160 b156 b85

theorem d15811 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u8x0 (d15740 v h) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : ¬ v 69 := u8x0 (d15789 v h) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b72 : v 72 := u8x0 (d15803 v h) (neg2 b27) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b267 : ¬ v 267 := u10x0 (d15806 v h) (neg2 b72) b69 b26 (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b265 : v 265 := u12x1 (d15804 v h) b267 (neg2 b72) (neg2 b70) b26 b19 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b75 : ¬ v 75 := u3x1 h.g23.c3278 (neg2 b125) b19
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b59 : v 59 := u5x0 h.g21.c2962 b61 (neg2 b94) b75 b76
  have b2 : v 2 := u5x0 (d12488 v h) b156 (neg2 b68) (neg2 b158) b155
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d15812 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 42 ∨ v 235 ∨ v 199 ∨ ¬ v 26 ∨ v 127 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15813 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 127 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b30 : ¬ v 30 := u8x0 (d15812 v h) (neg2 b42) b235 b199 (neg2 b26) b127 (neg2 b25) (neg2 b17)
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  exact u5x5 h.g44.c6256 b24 b127 b48 (neg2 b220) b235

theorem d15814 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 156 ∨ v 42 ∨ ¬ v 26 ∨ v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b21 : v 21 := u5x1 h.g12.c1427 b18 b22 b71 b72
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  have b5 : v 5 := u10x4 (d15724 v h) b71 b42 (neg2 b43) b72 b70 b18 b189 (neg2 b3) (neg2 b225)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b68 : ¬ v 68 := u4x1 (d14308 v h) b22 b11 (neg2 b75)
  have b32 : ¬ v 32 := u7x0 (d15549 v h) (neg2 b75) (neg2 b26) (neg2 b74) (neg2 b2) (neg2 b25) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b20 : ¬ v 20 := u17x2 (d15225 v h) b72 b68 b71 b124 b160 b78 (neg2 b106) b125 b161 b80 b123 b18 (neg2 b3) b41 (neg2 b5) (neg2 b225)
  have b287 : ¬ v 287 := u3x0 h.g47.c6651 (neg2 b220) b32
  have b172 : ¬ v 172 := u5x2 h.g40.c5188 b10 b122 b194 b230
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b77 : v 77 := u5x1 h.g13.c1439 b20 b78 (neg2 b75) b80
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b218 : v 218 := u5x1 (d15377 v h) b32 (neg2 b220) (neg2 b77) (neg2 b79)
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b235 : ¬ v 235 := u3x1 h.g47.c6655 (neg2 b288) b27
  have b50 : ¬ v 50 := u5x1 (d10792 v h) (neg2 b101) b18 (neg2 b90) (neg2 b5)
  exact u5x5 h.g35.c4471 b18 b127 b42 b50 b235

theorem d15815 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 19 ∨ v 42 ∨ ¬ v 43 ∨ v 18 ∨ v 72 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d15816 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 71 ∨ v 73 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15817 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 42 ∨ ¬ v 26 ∨ v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b19 : v 19 := u14x0 (d15814 v h) b156 b42 (neg2 b26) b127 b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b71 : v 71 := u7x0 (d15815 v h) (neg2 b19) b42 (neg2 b43) b18 b72 b70
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b76 : v 76 := u9x0 (d15816 v h) (neg2 b71) b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u4x4 h.g34.c4365 b122 b158 b194 b230

theorem d15818 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 26 ∨ v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b156 : v 156 := u13x0 (d15817 v h) b42 (neg2 b26) b127 b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b19 : ¬ v 19 := u7x1 (d15815 v h) b71 b42 (neg2 b43) b18 b72 b70
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15819 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 156 ∨ ¬ v 42 ∨ ¬ v 26 ∨ ¬ v 69 ∨ v 27 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d15820 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 19 ∨ v 66 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 26 ∨ v 72 ∨ v 70 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b45 : v 45 := u5x1 h.g17.c2143 b41 b66 b67 b48
  have b71 : ¬ v 71 := u9x0 (d11790 v h) b148 b182 b254 b218 b217 b181 b16 b253
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  exact u5x5 h.g12.c1409 b18 b21 b70 b71 b72

theorem d15821 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 19 ∨ v 18 ∨ v 72 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d15822 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 26 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 137 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b32 : ¬ v 32 := u14x0 (d15820 v h) (neg2 b19) b66 (neg2 b42) (neg2 b43) (neg2 b26) b72 b70 (neg2 b74) (neg2 b69) b41 (neg2 b3) (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1703 b27 b73 (neg2 b79) b32
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b71 : v 71 := u7x0 (d15821 v h) b34 (neg2 b35) (neg2 b19) b18 b72 b70
  have b76 : v 76 := u9x0 (d15816 v h) (neg2 b71) b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  exact u8x8 (d12046 v h) b22 b209 b245 (neg2 b76) b6 b12 (neg2 b71) b137

theorem d15823 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b42 : v 42 := u12x0 (d15818 v h) (neg2 b26) b127 b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b19 : ¬ v 19 := u13x0 (d15822 v h) (neg2 b42) (neg2 b43) (neg2 b26) b72 (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b137 (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b156 : v 156 := u12x1 (d15819 v h) b19 (neg2 b42) (neg2 b26) (neg2 b69) b27 b85 (neg2 b3) (neg2 b79) (neg2 b25) b81 (neg2 b225)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15824 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 271 ∨ v 10 ∨ ¬ v 29 ∨ v 156 ∨ v 127 ∨ ¬ v 106 ∨ v 231 ∨ v 233 ∨ v 161 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b45 : v 45 := u8x3 (d15772 v h) b265 b161 b160 b10 b21 b41 (neg2 b225)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c557 (neg2 b29) (neg2 b32) (neg2 b45)
  exact u5x5 h.g44.c6256 b24 b127 b48 (neg2 b220) b235

theorem d15825 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 122 ∨ v 21 ∨ v 120 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b76 : v 76 := u9x0 (d15816 v h) (neg2 b71) b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  exact u3x3 h.g23.c3253 (neg2 b121) (neg2 b76) b18

theorem d15826 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b26 : ¬ v 26 := u11x0 (d15823 v h) b127 b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b7 : v 7 := u5x2 (d12747 v h) b276 b274 (neg2 b261) b270
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b43 : v 43 := u13x0 (d15824 v h) (neg2 b271) b10 (neg2 b29) b156 b127 (neg2 b106) b231 b233 b161 b41 (neg2 b25) (neg2 b225)
  have b18 : v 18 := u12x0 (d15825 v h) (neg2 b122) b21 b120 b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b118 b6
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b8 : v 8 := u9x4 (d15072 v h) (neg2 b74) b20 b80 b77 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b153 : ¬ v 153 := u3x0 (d9547 v h) (neg2 b225) b49
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b252 : v 252 := u2x1 h.g52.c7116 (neg2 b344)
  have b230 : ¬ v 230 := u3x1 h.g52.c7118 (neg2 b344) b26
  have b52 : ¬ v 52 := u4x3 h.g8.c714 (neg2 b43) (neg2 b44) (neg2 b51)
  have b39 : v 39 := u5x1 h.g42.c5803 b13 b153 b189 (neg2 b252)
  have b35 : v 35 := u5x1 h.g37.c4754 b6 (neg2 b163) b194 b230
  have b55 : v 55 := u5x3 h.g20.c2661 b52 b77 b78 b80
  exact u4x4 h.g7.c661 (neg2 b35) (neg2 b39) (neg2 b51) (neg2 b55)

theorem d15827 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 267 ∨ v 43 ∨ v 18 ∨ v 261 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 154 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b124 : v 124 := u10x3 (d15749 v h) b261 b125 b155 b267 b43 b156 b154 b123 b6
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b19 : v 19 := u3x2 h.g23.c3270 (neg2 b124) (neg2 b74)
  have b71 : ¬ v 71 := u9x1 (d15816 v h) b76 b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  exact u7x7 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b72 b70

theorem d15828 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 269 ∨ v 261 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b156 : v 156 := u15x0 (d15827 v h) b267 b43 b18 b261 (neg2 b5) b72 (neg2 b69) b27 b154 (neg2 b3) (neg2 b79) (neg2 b25) b123 b6
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b166 : v 166 := u5x3 h.g26.c3556 (neg2 b168) b164 b165 b167
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  exact u3x3 h.g26.c3544 (neg2 b166) (neg2 b79) b28

theorem d15829 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 43 ∨ ¬ v 26 ∨ ¬ v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b71 : ¬ v 71 := u9x1 (d15816 v h) b76 b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b19 : ¬ v 19 := u7x1 (d15815 v h) b71 b42 (neg2 b43) b18 b72 b70
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b75 : v 75 := u5x3 h.g11.c1156 b6 (neg2 b69) b12 b76
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b38 : v 38 := u8x7 (d11296 v h) (neg2 b84) b176 b140 b210 b246 b245 b209
  exact u4x4 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34) (neg2 b38)

theorem d15830 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 127 ∨ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b43 : v 43 := u14x0 (d15828 v h) (neg2 b26) b269 b261 (neg2 b5) b72 (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b157 : ¬ v 157 := u12x0 (d15829 v h) (neg2 b43) (neg2 b26) (neg2 b127) b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b123 (neg2 b225)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b19 : ¬ v 19 := u7x1 (d15815 v h) b71 b42 (neg2 b43) b18 b72 b70
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15831 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b127 : v 127 := u10x0 (d15826 v h) b72 (neg2 b69) b27 (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b26 : ¬ v 26 := u11x0 (d15830 v h) (neg2 b127) b72 (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u7x2 (d15092 v h) (neg2 b29) b270 b269 (neg2 b3) (neg2 b25) (neg2 b17)
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b18 : v 18 := u15x3 (d15827 v h) b156 b267 b43 b261 (neg2 b5) b72 (neg2 b69) b27 b154 (neg2 b3) (neg2 b79) (neg2 b25) b123 b6
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b124 : v 124 := u10x3 (d15749 v h) b261 b125 b155 b267 b43 b156 b154 b123 b6
  exact u3x3 h.g23.c3270 (neg2 b124) (neg2 b74) b19

theorem d15832 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 127 ∨ ¬ v 26 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b76 : v 76 := u5x4 h.g14.c1701 b27 b73 b30 (neg2 b79)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d15833 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 26 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b261 : ¬ v 261 := u12x0 (d15832 v h) b127 (neg2 b26) (neg2 b72) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b5 : ¬ v 5 := u5x4 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b90)
  have b66 : v 66 := u8x4 (d8735 v h) b235 (neg2 b51) (neg2 b19) b41 (neg2 b43) b163 b127
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d15834 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b127 : v 127 := u11x0 (d15833 v h) (neg2 b26) (neg2 b72) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4507 b18 b34 b163 b235
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : ¬ v 90 := u5x3 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b5)
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d15835 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 18 ∨ v 127 ∨ v 235 ∨ v 162 ∨ ¬ v 106 ∨ v 161 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b163 : v 163 := u5x2 h.g35.c4447 b18 b127 b199 b235
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d15836 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 235 ∨ v 126 ∨ v 162 ∨ v 198 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 125 ∨ v 197 ∨ v 161 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  exact u12x12 (d11734 v h) (neg2 b69) b235 b197 b161 b125 b198 b126 b162 b160 b124 b196 b6

theorem d15837 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 43 ∨ v 18 ∨ v 127 ∨ ¬ v 19 ∨ v 235 ∨ v 198 ∨ ¬ v 106 ∨ v 195 ∨ v 197 ∨ v 41 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b5 : ¬ v 5 := u5x4 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b90)
  have b66 : v 66 := u8x4 (d8735 v h) b235 (neg2 b51) (neg2 b19) b41 (neg2 b43) b163 b127
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d15838 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 127 ∨ v 26 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b43 : v 43 := u9x0 (d15835 v h) b18 b127 b235 b162 (neg2 b106) b161 b41 (neg2 b225)
  have b261 : v 261 := u12x0 (d15837 v h) (neg2 b43) b18 b127 (neg2 b19) b235 b198 (neg2 b106) b195 b197 b41 b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b4 : v 4 := u3x2 h.g23.c3252 (neg2 b121) (neg2 b72)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b14 : ¬ v 14 := u7x4 (d15744 v h) (neg2 b2) (neg2 b44) (neg2 b4) (neg2 b42) b78 b80
  exact u5x5 h.g11.c1163 b6 (neg2 b69) b12 b14 (neg2 b72)

theorem d15839 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 127 ∨ v 235 ∨ v 162 ∨ ¬ v 106 ∨ v 161 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d15840 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 18 ∨ ¬ v 72 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d15841 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 26 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : v 18 := u13x0 (d15838 v h) b127 b26 (neg2 b72) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) b80 (neg2 b25) b118 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b43 : v 43 := u8x0 (d15839 v h) b127 b235 b162 (neg2 b106) b161 b41 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b22 : ¬ v 22 := u8x0 (d15840 v h) (neg2 b18) (neg2 b72) (neg2 b2) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b17)
  have b261 : v 261 := u9x0 (d15783 v h) b157 b265 b22 b156 b154 b322 b320 b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b86 : ¬ v 86 := u3x1 h.g23.c3239 (neg2 b119) b42
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d15842 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : v 72 := u8x0 (d15831 v h) (neg2 b69) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b26 : ¬ v 26 := u10x0 (d15834 v h) (neg2 b72) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b127 : v 127 := u12x0 (d15841 v h) b26 (neg2 b72) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) b80 (neg2 b25) b118 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b50 : v 50 := u5x3 h.g35.c4507 b18 b34 b163 b235
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b90 : ¬ v 90 := u5x3 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b5)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d15843 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 234 ∨ v 199 ∨ ¬ v 26 ∨ v 18 ∨ v 127 ∨ ¬ v 73 ∨ v 160 ∨ v 101 ∨ v 27 ∨ v 159 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b29 : v 29 := u12x0 (d15316 v h) b160 b231 b101 b123 (neg2 b79) (neg2 b26) b27 b19 b159 (neg2 b25) (neg2 b17)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d15844 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 234 ∨ v 199 ∨ ¬ v 26 ∨ v 18 ∨ v 127 ∨ v 233 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b93 : v 93 := u2x1 h.g31.c3955 (neg2 b231)
  exact u2x2 (d7931 v h) (neg2 b93) b57

theorem d15845 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 19 ∨ ¬ v 105 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b59 : v 59 := u3x2 h.g22.c3134 (neg2 b105) (neg2 b93)
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d15846 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 235 ∨ ¬ v 42 ∨ ¬ v 220 ∨ ¬ v 26 ∨ v 127 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  exact u5x5 h.g44.c6256 b24 b127 b48 (neg2 b220) b235

theorem d15847 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 18 ∨ v 127 ∨ v 101 ∨ v 27 ∨ v 41 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b19 : v 19 := u15x0 (d15843 v h) b234 b199 (neg2 b26) b18 b127 (neg2 b73) b160 b101 b27 b159 (neg2 b79) (neg2 b25) b123 (neg2 b17)
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b93 : ¬ v 93 := u4x0 (d15845 v h) (neg2 b19) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b32 : ¬ v 32 := u8x0 (d15846 v h) b235 (neg2 b42) (neg2 b220) (neg2 b26) b127 (neg2 b25) (neg2 b17)
  have b29 : v 29 := u5x1 h.g15.c1739 b27 b74 (neg2 b79) b32
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d15848 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 43 ∨ ¬ v 26 ∨ v 18 ∨ v 265 ∨ v 101 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u12x0 (d15316 v h) b160 b231 b101 b123 (neg2 b79) (neg2 b26) b27 b19 b159 (neg2 b25) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b75 : v 75 := u5x3 h.g11.c1174 b6 b10 (neg2 b70) b76
  have b45 : v 45 := u8x3 (d15772 v h) b265 b161 b160 b10 b21 b41 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b68 : ¬ v 68 := u8x0 (d15258 v h) b205 b241 b169 b170 b242 b206 b9
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  exact u9x9 (d15276 v h) b116 (neg2 b29) b68 b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)

theorem d15849 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 43 ∨ ¬ v 26 ∨ v 18 ∨ v 127 ∨ ¬ v 5 ∨ v 160 ∨ v 233 ∨ v 161 ∨ v 159 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b234 : v 234 := u8x1 (d15844 v h) b42 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  exact u3x3 h.g26.c3522 (neg2 b162) (neg2 b96) b59

theorem d15850 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 182 ∨ ¬ v 198 ∨ ¬ v 19 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b51 : v 51 := u3x2 h.g31.c3986 (neg2 b234) (neg2 b92)
  have b59 : v 59 := u3x2 h.g29.c3754 (neg2 b198) (neg2 b96)
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b224 : ¬ v 224 := u3x0 h.g31.c3920 (neg2 b92) b49
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b183 : v 183 := u4x3 h.g28.c3656 (neg2 b184) b181 b182
  have b87 : v 87 := u2x1 h.g27.c3648 (neg2 b183)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  exact u2x2 h.g30.c3897 (neg2 b222) b94

theorem d15851 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 198 ∨ v 231 ∨ ¬ v 19 ∨ ¬ v 26 ∨ v 18 ∨ v 127 ∨ v 101 ∨ v 233 ∨ v 41 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b234 : ¬ v 234 := u6x0 (d15850 v h) b182 (neg2 b198) (neg2 b19) b41 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b380 : v 380 := u4x2 (d8179 v h) b49 (neg2 b92) (neg2 b225)
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b183 : v 183 := u4x3 h.g28.c3656 (neg2 b184) b181 b182
  have b32 : v 32 := u3x2 h.g27.c3652 (neg2 b183) (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b56 : ¬ v 56 := u4x3 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b50)
  exact u5x5 h.g44.c6250 b24 b127 (neg2 b184) b56 b235

theorem d15852 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 18 ∨ v 127 ∨ v 101 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b43 : v 43 := u11x0 (d15847 v h) (neg2 b26) b18 b127 b101 b27 b41 (neg2 b79) (neg2 b25) b123 (neg2 b225)
  have b19 : v 19 := u13x0 (d15848 v h) (neg2 b43) (neg2 b26) b18 b265 b101 b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b93 : ¬ v 93 := u4x0 (d15845 v h) (neg2 b19) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b199 : v 199 := u12x0 (d15849 v h) (neg2 b43) (neg2 b26) b18 b127 (neg2 b5) b160 b233 b161 b159 (neg2 b25) b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b42 : v 42 := u13x0 (d15851 v h) (neg2 b198) b231 (neg2 b19) (neg2 b26) b18 b127 b101 b233 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b67 : ¬ v 67 := u6x3 (d14628 v h) b2 (neg2 b21) b6 b265 (neg2 b225)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  exact u7x7 (d8341 v h) b45 b322 b350 b41 b66 (neg2 b208) b67

theorem d15853 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 127 ∨ v 72 ∨ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b26 : ¬ v 26 := u11x0 (d15852 v h) b18 b127 b101 b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b76 : ¬ v 76 := u8x3 (d12046 v h) b22 b209 b245 b6 b12 (neg2 b71) b137
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d15854 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 88 ∨ ¬ v 30 ∨ v 156 ∨ v 155 ∨ ¬ v 18 ∨ v 127 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 124 ∨ v 233 ∨ v 125 ∨ v 27 ∨ v 41 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b261 : v 261 := u10x0 (d15749 v h) b125 b155 b124 b267 b43 b156 b154 b123 b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  exact u4x4 h.g6.c559 (neg2 b30) (neg2 b32) (neg2 b46) (neg2 b48)

theorem d15855 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 43 ∨ ¬ v 88 ∨ v 120 ∨ v 119 ∨ ¬ v 5 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u3x3 h.g23.c3255 (neg2 b121) (neg2 b88) b42

theorem d15856 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 72 ∨ v 69 ∨ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : v 18 := u11x0 (d15853 v h) b127 b72 b69 b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b43 : v 43 := u17x0 (d15854 v h) (neg2 b88) (neg2 b30) b156 b155 (neg2 b18) b127 (neg2 b73) (neg2 b5) b124 b233 b125 b27 b41 (neg2 b25) b123 (neg2 b225)
  have b122 : ¬ v 122 := u7x0 (d15855 v h) (neg2 b43) (neg2 b88) b120 b119 (neg2 b5) b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b157 : v 157 := u9x1 (d15783 v h) b261 b265 b22 b156 b154 b322 b320 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  exact u4x4 (d8179 v h) b49 (neg2 b92) b380 (neg2 b225)

theorem d15857 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 18 ∨ v 72 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b69 : ¬ v 69 := u7x0 (d15842 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b127 : v 127 := u10x0 (d15856 v h) b72 b69 b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b88 : ¬ v 88 := u3x1 h.g24.c3288 (neg2 b126) b43
  have b156 : v 156 := u7x1 (d15213 v h) b88 b155 b160 b161 b18 b85
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b63 : v 63 := u3x2 h.g50.c6990 (neg2 b328) (neg2 b216)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b46 : v 46 := u3x2 h.g52.c7164 (neg2 b349) (neg2 b212)
  have b31 : ¬ v 31 := u4x1 h.g7.c600 (neg2 b26) (neg2 b58) (neg2 b63)
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b21 : ¬ v 21 := u4x0 h.g5.c443 (neg2 b22) (neg2 b45) (neg2 b46)
  have b315 : ¬ v 315 := u3x0 h.g49.c6882 (neg2 b216) b31
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d15859 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 59 ∨ ¬ v 35 ∨ ¬ v 96 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b58 : v 58 := u3x2 h.g26.c3489 (neg2 b157) (neg2 b96)
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d15860 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 42 ∨ ¬ v 43 ∨ v 4 ∨ ¬ v 158 ∨ ¬ v 126 ∨ v 72 ∨ ¬ v 5 ∨ v 69 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b35 : v 35 := u3x2 h.g31.c3984 (neg2 b234) (neg2 b84)
  have b59 : v 59 := u3x2 h.g24.c3290 (neg2 b126) (neg2 b96)
  have b157 : ¬ v 157 := u5x0 (d15859 v h) (neg2 b59) (neg2 b35) (neg2 b96) (neg2 b84)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b2 : v 2 := u7x1 (d15736 v h) b71 (neg2 b5) b42 (neg2 b43) b72 b69
  exact u7x7 (d10877 v h) (neg2 b59) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69

theorem d15861 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ v 235 ∨ v 199 ∨ ¬ v 26 ∨ v 163 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d15862 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 199 ∨ ¬ v 26 ∨ v 74 ∨ v 18 ∨ v 163 ∨ v 27 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b29 : ¬ v 29 := u8x0 (d15861 v h) (neg2 b34) b235 b199 (neg2 b26) b163 (neg2 b25) (neg2 b17)
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6289 b24 b40 b163 b199 b235

theorem d15863 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 43 ∨ v 4 ∨ ¬ v 158 ∨ ¬ v 126 ∨ v 72 ∨ ¬ v 5 ∨ v 69 ∨ v 154 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b35 : v 35 := u3x2 h.g31.c3984 (neg2 b234) (neg2 b84)
  have b42 : v 42 := u10x1 (d15860 v h) (neg2 b234) (neg2 b43) b4 (neg2 b158) (neg2 b126) b72 (neg2 b5) b69 b154
  have b59 : v 59 := u3x2 h.g24.c3290 (neg2 b126) (neg2 b96)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b58 : ¬ v 58 := u4x2 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b59)
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d15864 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 43 ∨ v 4 ∨ ¬ v 26 ∨ v 18 ∨ v 163 ∨ ¬ v 158 ∨ ¬ v 126 ∨ v 72 ∨ v 195 ∨ ¬ v 5 ∨ v 196 ∨ v 69 ∨ v 27 ∨ v 154 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b199 : v 199 := u10x1 (d15862 v h) b235 (neg2 b26) b74 b18 b163 b27 (neg2 b79) (neg2 b25) (neg2 b17)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b157 : ¬ v 157 := u3x1 (d12328 v h) (neg2 b126) (neg2 b198)
  have b35 : v 35 := u3x2 h.g29.c3752 (neg2 b198) (neg2 b84)
  have b51 : v 51 := u3x2 h.g24.c3289 (neg2 b126) (neg2 b92)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b2 : ¬ v 2 := u7x1 (d10878 v h) (neg2 b51) b72 b71 (neg2 b43) (neg2 b5) b69
  have b42 : v 42 := u7x3 (d15736 v h) b71 b2 (neg2 b5) (neg2 b43) b72 b69
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b50 : ¬ v 50 := u4x2 h.g8.c708 (neg2 b42) (neg2 b43) (neg2 b51)
  exact u5x5 h.g35.c4507 b18 b34 b163 b50 b235

theorem d15865 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 105 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b231 : v 231 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b93 : v 93 := u2x1 h.g31.c3955 (neg2 b231)
  have b19 : v 19 := u3x2 h.g31.c3958 (neg2 b231) (neg2 b73)
  exact u4x4 (d15845 v h) (neg2 b93) (neg2 b19) (neg2 b105) (neg2 b17)

theorem d15866 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 18 ∨ v 72 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u7x0 (d15842 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u10x0 (d15856 v h) b72 b69 b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b43 : v 43 := u10x0 (d15857 v h) (neg2 b26) b18 b72 (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b234 : ¬ v 234 := u10x0 (d15863 v h) (neg2 b43) b4 (neg2 b158) (neg2 b126) b72 (neg2 b5) b69 b154 b189
  have b235 : v 235 := u18x0 (d15864 v h) (neg2 b43) b4 (neg2 b26) b18 b163 (neg2 b158) (neg2 b126) b72 b195 (neg2 b5) b196 b69 b27 b154 (neg2 b79) (neg2 b25) (neg2 b17)
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d15867 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 72 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u7x0 (d15842 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b26 : ¬ v 26 := u9x0 (d15866 v h) b18 b72 (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b76 : ¬ v 76 := u8x3 (d12046 v h) b22 b209 b245 b6 b12 (neg2 b71) b137
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d15868 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u7x0 (d15842 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b127 : v 127 := u10x0 (d15856 v h) b72 b69 b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b18 : v 18 := u8x0 (d15867 v h) b72 (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b198 : ¬ v 198 := u3x2 (d12328 v h) (neg2 b126) (neg2 b157)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b43 : v 43 := u3x2 h.g24.c3288 (neg2 b126) (neg2 b88)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b234 : ¬ v 234 := u10x0 (d15863 v h) (neg2 b43) b4 (neg2 b158) (neg2 b126) b72 (neg2 b5) b69 b154 b189
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c531 (neg2 b30) (neg2 b32) (neg2 b38)
  exact u9x9 (d11706 v h) b163 b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)

theorem d15869 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b27 : ¬ v 27 := u7x0 (d15811 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b69 : ¬ v 69 := u7x0 (d15842 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b72 : v 72 := u7x0 (d15868 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15870 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 18 ∨ v 71 ∨ v 72 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u7x3 (d12372 v h) b72 b18 b71 b69 (neg2 b17) (neg2 b25)
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  exact u4x4 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d15871 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 71 ∨ v 72 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : v 26 := u7x3 (d12372 v h) b72 b18 b71 b69 (neg2 b17) (neg2 b25)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b41 : ¬ v 41 := u7x0 (d15870 v h) b18 b71 b72 b69 (neg2 b25) (neg2 b17)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d15872 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : ¬ v 3 := u6x0 (d15869 v h) (neg2 b79) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b18 : v 18 := u6x0 (d15871 v h) b71 b72 b3 (neg2 b25) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b41 : ¬ v 41 := u8x6 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b25)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d15873 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 5 ∨ v 277 ∨ ¬ v 163 ∨ v 199 ∨ v 43 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 19 ∨ v 72 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g31.c3977 (neg2 b233) b43
  have b71 : ¬ v 71 := u3x1 h.g31.c3973 (neg2 b233) b6
  have b75 : ¬ v 75 := u3x1 h.g31.c3974 (neg2 b233) b19
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b73 : ¬ v 73 := u5x1 h.g12.c1391 b18 (neg2 b74) b71 b72
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b15 : ¬ v 15 := u14x1 (d15718 v h) b75 (neg2 b220) b76 b10 b277 b199 b43 b5 b73 (neg2 b2) (neg2 b69) b18 b6
  exact u3x3 h.g46.c6552 (neg2 b275) (neg2 b220) b15

theorem d15874 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 233 ∨ ¬ v 275 ∨ ¬ v 163 ∨ v 199 ∨ v 43 ∨ v 350 ∨ v 348 ∨ v 85 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b88 : ¬ v 88 := u3x1 h.g31.c3985 (neg2 b234) b43
  have b76 : ¬ v 76 := u3x1 h.g31.c3982 (neg2 b234) b19
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b70 : ¬ v 70 := u6x0 (d8155 v h) b6 b162 b43 (neg2 b163) b5
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b42 : ¬ v 42 := u8x1 (d15721 v h) b76 b75 (neg2 b87) b43 b5 b73 (neg2 b2)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u11x11 (d15720 v h) b42 (neg2 b13) (neg2 b216) b233 b199 (neg2 b2) b231 b18 (neg2 b26) (neg2 b27) (neg2 b25)

theorem d15875 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 42 ∨ v 5 ∨ v 43 ∨ v 41 ∨ v 19 ∨ ¬ v 27 ∨ v 4 ∨ ¬ v 26 ∨ v 18 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : v 74 := u16x8 (d15733 v h) b5 (neg2 b42) b43 b155 b160 b196 b124 b106 b18 (neg2 b26) b19 (neg2 b27) b41 b123 (neg2 b225)
  exact u3x3 (d12722 v h) b18 b101 (neg2 b74)

theorem d15876 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 66 ∨ ¬ v 42 ∨ v 235 ∨ ¬ v 275 ∨ v 330 ∨ v 5 ∨ v 277 ∨ v 365 ∨ v 309 ∨ v 337 ∨ ¬ v 2 ∨ v 366 ∨ v 338 ∨ v 310 ∨ v 278 ∨ v 158 ∨ v 127 ∨ v 41 ∨ v 4 ∨ ¬ v 69 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b24 : v 24 := u5x0 h.g44.c6256 b127 b48 (neg2 b220) b235
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b279 : ¬ v 279 := u3x0 h.g46.c6585 (neg2 b220) b16
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b244 : v 244 := u2x1 h.g46.c6586 (neg2 b280)
  have b230 : ¬ v 230 := u3x1 h.g46.c6588 (neg2 b280) b4
  have b40 : v 40 := u5x1 h.g44.c6211 b16 b158 (neg2 b220) b230
  have b21 : ¬ v 21 := u4x0 h.g5.c417 (neg2 b24) (neg2 b37) (neg2 b40)
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b311 : ¬ v 311 := u3x0 h.g49.c6848 (neg2 b208) b21
  exact u12x12 (d9773 v h) b21 (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5

theorem d15877 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 127 ∨ ¬ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b233 : ¬ v 233 := u14x0 (d15873 v h) b5 b277 (neg2 b163) b199 b43 b378 b376 b85 b19 b72 b18 (neg2 b69) (neg2 b225)
  have b234 : ¬ v 234 := u16x0 (d15874 v h) b233 (neg2 b275) (neg2 b163) b199 b43 b350 b348 b85 b19 (neg2 b27) (neg2 b26) b18 (neg2 b69) (neg2 b25) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b70 : ¬ v 70 := u12x0 (d15875 v h) (neg2 b42) b5 b43 b41 b19 (neg2 b27) b4 (neg2 b26) b18 b123 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b162 : ¬ v 162 := u23x0 (d15876 v h) b66 (neg2 b42) b235 (neg2 b275) b330 b5 b277 b365 b309 b337 (neg2 b2) b366 b338 b310 b278 b158 b127 b41 b4 (neg2 b69) b33 (neg2 b225)
  have b161 : v 161 := u8x5 (d15839 v h) b43 b127 b235 b162 (neg2 b106) b41 (neg2 b225)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b76 : v 76 := u8x0 (d15721 v h) (neg2 b42) b75 (neg2 b87) b43 b5 b73 (neg2 b2)
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b194 : ¬ v 194 := u3x1 h.g52.c7135 (neg2 b346) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g43.c5883 b14 b39 b158 b194 b230

theorem d15878 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 43 ∨ v 189 ∨ v 19 ∨ ¬ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b71 : ¬ v 71 := u3x1 h.g31.c3973 (neg2 b233) b6
  have b75 : ¬ v 75 := u3x1 h.g31.c3974 (neg2 b233) b19
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b5 : v 5 := u10x4 (d15724 v h) b71 b42 (neg2 b43) b72 b70 b18 b189 (neg2 b3) (neg2 b225)
  have b2 : v 2 := u4x2 (d7844 v h) b70 b71 b72
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d15879 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 5 ∨ v 42 ∨ ¬ v 43 ∨ v 127 ∨ v 189 ∨ v 19 ∨ v 72 ∨ v 4 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u10x10 (d15724 v h) b71 b42 (neg2 b43) b72 b5 b70 b18 b189 (neg2 b3) (neg2 b225)

theorem d15880 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 5 ∨ v 42 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 19 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  exact u16x16 (d15735 v h) b5 b42 b155 b119 b160 b196 b106 (neg2 b26) b19 b378 b376 b85 (neg2 b3) (neg2 b25) b118 (neg2 b225)

theorem d15881 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 42 ∨ ¬ v 43 ∨ v 127 ∨ v 378 ∨ v 189 ∨ v 376 ∨ v 85 ∨ v 19 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b199 : v 199 := u12x0 (d15879 v h) b5 b42 (neg2 b43) b127 b189 b19 b72 b4 b18 (neg2 b3) (neg2 b225)
  have b10 : v 10 := u4x2 (d15761 v h) b5 (neg2 b199) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b261 : ¬ v 261 := u4x3 (d12763 v h) b276 b275 b5
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b70 : ¬ v 70 := u12x0 (d15880 v h) b5 b42 b378 b376 b85 b19 (neg2 b26) (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b71 : v 71 := u10x0 (d15724 v h) b42 (neg2 b43) b72 b5 b70 b18 b189 (neg2 b3) (neg2 b225)
  have b23 : v 23 := u5x3 h.g12.c1415 b18 b21 b70 b72
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b20 : v 20 := u5x0 h.g13.c1499 b21 (neg2 b74) b79 b80
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  exact u4x4 h.g5.c441 (neg2 b20) (neg2 b23) (neg2 b44) (neg2 b47)

theorem d15882 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b43 : v 43 := u10x0 (d15877 v h) b127 (neg2 b27) b72 (neg2 b26) b18 (neg2 b69) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b5 : v 5 := u18x0 (d15881 v h) b42 (neg2 b43) b127 b378 b189 b376 b85 b19 b72 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u11x11 (d15716 v h) (neg2 b5) b230 b122 b194 (neg2 b43) (neg2 b220) b71 b72 (neg2 b26) (neg2 b27) (neg2 b225)

theorem d15883 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b127 : v 127 := u10x0 (d15882 v h) (neg2 b27) b72 (neg2 b26) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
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
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u11x11 (d15716 v h) (neg2 b5) b230 b122 b194 (neg2 b43) (neg2 b220) b71 b72 (neg2 b26) (neg2 b27) (neg2 b225)

theorem d15884 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 227 ∨ v 191 ∨ v 119 ∨ v 42 ∨ v 190 ∨ v 226 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d15885 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 155 ∨ v 227 ∨ v 191 ∨ v 119 ∨ ¬ v 107 ∨ v 160 ∨ v 42 ∨ v 190 ∨ v 226 ∨ v 154 ∨ v 159 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b88 : ¬ v 88 := u13x0 (d15884 v h) b43 b120 b228 b192 b227 b191 b119 b42 b190 b226 b118 b6
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u3x3 h.g45.c6432 (neg2 b261) (neg2 b127) b6

theorem d15886 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 27 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b78 : v 78 := u7x2 (d15557 v h) (neg2 b41) b79 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b77 : v 77 := u7x4 (d15480 v h) (neg2 b41) b80 b79 (neg2 b8) (neg2 b3) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b74 : ¬ v 74 := u6x3 (d11500 v h) (neg2 b78) (neg2 b17) b27 b105 (neg2 b25)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b43 : v 43 := u18x0 (d15885 v h) b120 b228 b192 b156 b155 b227 b191 b119 (neg2 b107) b160 b42 b190 b226 b154 b159 b118 b6
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d15887 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 265 ∨ v 43 ∨ v 41 ∨ v 27 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b42 : v 42 := u14x0 (d15747 v h) b87 b101 b227 b119 b226 b43 b120 b228 b378 b376 b85 b118 b6
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u8x8 (d15772 v h) b265 b161 b160 b45 b10 b21 b41 (neg2 b225)

theorem d15888 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 74 ∨ ¬ v 77 ∨ v 127 ∨ v 199 ∨ v 43 ∨ v 27 ∨ v 4 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b230 : ¬ v 230 := u5x4 h.g35.c4466 b18 b127 b42 b199
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  have b208 : v 208 := u2x1 h.g46.c6578 (neg2 b279)
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b37 : v 37 := u5x1 h.g40.c5236 b10 b158 (neg2 b208) b230
  have b35 : v 35 := u5x1 h.g37.c4764 b6 b43 b194 (neg2 b235)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b12 : v 12 := u3x2 h.g46.c6583 (neg2 b279) (neg2 b212)
  have b30 : v 30 := u3x2 h.g47.c6649 (neg2 b287) (neg2 b212)
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15889 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 43 ∨ v 41 ∨ v 27 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b70 : ¬ v 70 := u11x0 (d15887 v h) b265 b43 b41 b27 (neg2 b26) b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b42 : v 42 := u14x0 (d15888 v h) b10 (neg2 b21) (neg2 b74) (neg2 b77) b127 b199 b43 b27 b4 b18 (neg2 b69) (neg2 b25) b6
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b235 : v 235 := u5x4 h.g39.c5034 b20 b127 b44 b199
  have b240 : ¬ v 240 := u5x4 h.g39.c5035 b20 b127 b44 b199
  have b35 : v 35 := u5x1 h.g38.c4844 b27 b43 b204 b240
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b12 : v 12 := u3x2 h.g46.c6583 (neg2 b279) (neg2 b212)
  have b30 : v 30 := u3x2 h.g47.c6649 (neg2 b287) (neg2 b212)
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15890 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 42 ∨ v 43 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 226 ∨ v 4 ∨ v 18 ∨ v 105 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  exact u14x14 (d15747 v h) b42 b87 b101 b227 b119 b226 b43 b120 b228 b378 b376 b85 b118 b6

theorem d15893 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 163 ∨ v 199 ∨ v 20 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d15894 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 163 ∨ v 261 ∨ ¬ v 127 ∨ v 199 ∨ v 43 ∨ v 28 ∨ v 20 ∨ v 27 ∨ v 18 ∨ ¬ v 3 ∨ v 79 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b235 : v 235 := u7x0 (d15893 v h) (neg2 b7) (neg2 b2) b163 b199 b20 b18
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b204 : v 204 := u5x3 h.g37.c4818 b27 (neg2 b127) b43 (neg2 b235)
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  exact u3x3 h.g47.c6648 (neg2 b287) (neg2 b204) b28

theorem d15895 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u10x0 (d15886 v h) b27 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b81 (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u12x0 (d15889 v h) b43 b41 b27 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b101 : ¬ v 101 := u14x0 (d15894 v h) b163 b261 (neg2 b127) b199 b43 b28 b20 b27 b18 (neg2 b3) b79 b80 (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b42 : v 42 := u12x1 (d15890 v h) (neg2 b70) b43 b378 b376 b85 b226 b4 b18 b105 b118 b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b125 : v 125 := u10x1 (d15749 v h) b261 b155 b124 b267 b43 b156 b154 b123 b6
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d15896 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 277 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 127 ∨ v 20 ∨ v 4 ∨ v 18 ∨ ¬ v 69 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b235 : ¬ v 235 := u3x1 h.g46.c6589 (neg2 b280) b6
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d15897 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 42 ∨ v 127 ∨ v 20 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b60 : v 60 := u5x4 h.g39.c5036 b20 b127 b44 b199
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d15898 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 29 ∨ v 78 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 42 ∨ v 127 ∨ ¬ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 20 ∨ v 4 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b261 : v 261 := u10x0 (d15896 v h) b277 (neg2 b7) (neg2 b2) b127 b20 b4 b18 (neg2 b69) b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b199 : v 199 := u8x0 (d15897 v h) b44 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b244 : v 244 := u2x1 h.g46.c6586 (neg2 b280)
  have b230 : ¬ v 230 := u3x1 h.g46.c6588 (neg2 b280) b4
  have b37 : v 37 := u5x1 h.g41.c5396 b29 b168 b204 (neg2 b244)
  have b35 : v 35 := u5x1 h.g37.c4757 b6 (neg2 b163) (neg2 b199) b230
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15899 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 42 ∨ v 127 ∨ ¬ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 189 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b5 : ¬ v 5 := u22x0 (d15898 v h) b29 b78 (neg2 b7) (neg2 b2) b42 b127 (neg2 b43) b378 b322 b350 b376 b348 b320 b85 b20 b4 b18 (neg2 b69) b79 b80 b6
  have b19 : v 19 := u18x8 (d15881 v h) b5 b42 (neg2 b43) b127 b378 b189 b376 b85 b72 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b44 : v 44 := u8x1 (d15897 v h) b199 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d15901 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 74 ∨ ¬ v 70 ∨ v 42 ∨ v 127 ∨ v 27 ∨ v 4 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b208 : v 208 := u2x1 h.g46.c6578 (neg2 b279)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  exact u5x5 h.g15.c1740 b27 b29 b74 b31 b76

theorem d15902 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 155 ∨ v 74 ∨ ¬ v 70 ∨ v 265 ∨ v 27 ∨ v 154 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u6x6 (d12257 v h) b265 b266 b276 b273 b10 b21

theorem d15903 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 127 ∨ ¬ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 189 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b101 : ¬ v 101 := u22x0 (d15899 v h) b42 b127 (neg2 b43) b378 b322 b350 b189 b376 b348 b320 b85 b27 b72 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b199 : v 199 := u12x0 (d15901 v h) b74 (neg2 b70) b42 b127 b27 b4 b18 (neg2 b69) (neg2 b25) b118 b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b244 : v 244 := u2x1 h.g46.c6586 (neg2 b280)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d15904 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 42 ∨ v 127 ∨ ¬ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 20 ∨ v 27 ∨ v 18 ∨ ¬ v 3 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b235 : v 235 := u5x4 h.g39.c5034 b20 b127 b44 b199
  have b240 : ¬ v 240 := u5x4 h.g39.c5035 b20 b127 b44 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b35 : v 35 := u5x1 h.g38.c4836 b27 (neg2 b163) b204 (neg2 b235)
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15905 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 189 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 27 ∨ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b42 : v 42 := u21x0 (d15903 v h) b127 (neg2 b43) b378 b322 b350 b189 b376 b348 b320 b85 b27 b72 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b101 : ¬ v 101 := u19x0 (d15904 v h) (neg2 b42) b127 (neg2 b43) b378 b322 b350 b376 b348 b320 b85 b20 b27 b18 (neg2 b3) b79 b80 (neg2 b25) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b7 : v 7 := u5x3 (d12762 v h) b276 (neg2 b261) b270 b5
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d15906 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 286 ∨ v 309 ∨ v 19 ∨ ¬ v 74 ∨ ¬ v 77 ∨ v 278 ∨ v 310 ∨ v 285 ∨ v 277 ∨ v 27 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b12 : v 12 := u3x2 h.g46.c6583 (neg2 b279) (neg2 b212)
  have b30 : v 30 := u3x2 h.g47.c6649 (neg2 b287) (neg2 b212)
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15907 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 278 ∨ ¬ v 127 ∨ ¬ v 43 ∨ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b277 : ¬ v 277 := u3x0 h.g46.c6565 (neg2 b127) b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g5.c435 (neg2 b21) (neg2 b43) (neg2 b45)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b235 : ¬ v 235 := u14x0 (d15906 v h) b286 b309 b19 (neg2 b74) (neg2 b77) b278 b310 b285 b277 b27 (neg2 b69) (neg2 b25) b6
  have b199 : v 199 := u7x4 (d15893 v h) b235 (neg2 b7) (neg2 b2) b163 b20 b18
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b12 : v 12 := u3x2 h.g46.c6591 (neg2 b280) (neg2 b248)
  have b30 : v 30 := u3x2 h.g47.c6657 (neg2 b288) (neg2 b248)
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15908 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u9x0 (d15883 v h) b72 (neg2 b26) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u10x0 (d15886 v h) b27 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b43 : v 43 := u9x0 (d15895 v h) b27 (neg2 b26) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u20x0 (d15905 v h) (neg2 b43) b378 b322 b350 b189 b376 b348 b320 b85 b27 b72 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b101 : ¬ v 101 := u11x0 (d15907 v h) b278 (neg2 b127) (neg2 b43) b27 b18 (neg2 b69) b79 b80 (neg2 b25) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b68 : v 68 := u9x2 (d15276 v h) b116 (neg2 b29) b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b2 : v 2 := u5x0 (d12488 v h) b156 (neg2 b68) (neg2 b158) b155
  have b9 : v 9 := u8x7 (d15258 v h) (neg2 b68) b205 b241 b169 b170 b242 b206
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15909 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 22 ∨ v 196 ∨ v 160 ∨ v 155 ∨ v 119 ∨ v 5 ∨ ¬ v 106 ∨ ¬ v 2 ∨ v 41 ∨ v 121 ∨ v 157 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 154 ∨ ¬ v 69 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b267 : ¬ v 267 := u8x0 (d15523 v h) b157 b154 b155 b196 b43 b198 b195
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b42 : v 42 := u9x1 (d15728 v h) (neg2 b163) b121 b162 b119 b160 b159 b118 b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b45 : v 45 := u3x2 h.g52.c7163 (neg2 b349) (neg2 b208)
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b248 : ¬ v 248 := u5x4 h.g41.c5478 b11 b38 b153 b189
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d15910 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 72 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b43 : v 43 := u19x0 (d15909 v h) b22 b196 b160 b155 b119 b5 (neg2 b106) (neg2 b2) b41 b121 b157 b162 b234 b198 b154 (neg2 b69) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b71 : v 71 := u16x1 (d15727 v h) (neg2 b267) b75 b157 b198 b196 (neg2 b74) b73 (neg2 b2) b195 b18 (neg2 b26) (neg2 b27) b154 (neg2 b3) (neg2 b225)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  exact u3x3 h.g28.c3741 (neg2 b197) (neg2 b71) b6

theorem d15911 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 127 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 43 ∨ v 27 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 4 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b42 : ¬ v 42 := u19x1 (d15904 v h) (neg2 b101) b127 (neg2 b43) b378 b322 b350 b376 b348 b320 b85 b20 b27 b18 (neg2 b3) b79 b80 (neg2 b25) (neg2 b225)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b110 : ¬ v 110 := u2x1 h.g56.c7484 (neg2 b109)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b5 : ¬ v 5 := u22x0 (d15898 v h) b29 b78 (neg2 b7) (neg2 b2) b42 b127 (neg2 b43) b378 b322 b350 b376 b348 b320 b85 b20 b4 b18 (neg2 b69) b79 b80 b6
  have b19 : v 19 := u15x11 (d15577 v h) (neg2 b101) b110 b198 b234 b162 b126 b20 b27 (neg2 b25) b128 b118 (neg2 b3) b5 (neg2 b225)
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b44 : v 44 := u8x1 (d15897 v h) b199 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d15912 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 72 ∨ v 4 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b101 : ¬ v 101 := u23x0 (d15911 v h) b127 b378 b322 b350 b376 b348 b320 b85 (neg2 b43) b27 b126 b162 b234 b198 b4 b18 (neg2 b69) b79 b80 (neg2 b25) b81 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b75 : v 75 := u5x3 h.g11.c1148 b6 (neg2 b69) (neg2 b70) (neg2 b72)
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d15913 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b72 : v 72 := u8x0 (d15908 v h) (neg2 b26) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b27 : ¬ v 27 := u8x0 (d15910 v h) (neg2 b72) (neg2 b26) b18 (neg2 b69) (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u10x0 (d15886 v h) b27 (neg2 b26) b18 (neg2 b69) b79 b80 (neg2 b25) b81 (neg2 b225)
  have b43 : v 43 := u9x0 (d15895 v h) b27 (neg2 b26) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b127 : v 127 := u19x0 (d15912 v h) b378 b322 b350 b376 b348 b320 b85 (neg2 b43) b27 (neg2 b72) b4 b18 (neg2 b69) b79 b80 (neg2 b25) b81 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b101 : ¬ v 101 := u11x0 (d15907 v h) b278 (neg2 b127) (neg2 b43) b27 b18 (neg2 b69) b79 b80 (neg2 b25) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b75 : v 75 := u5x3 h.g11.c1148 b6 (neg2 b69) (neg2 b70) (neg2 b72)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u3x3 h.g25.c3477 (neg2 b156) (neg2 b75) b18

theorem d15914 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 4 ∨ v 199 ∨ ¬ v 20 ∨ ¬ v 74 ∨ v 127 ∨ v 19 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b230 : ¬ v 230 := u5x4 h.g35.c4466 b18 b127 b42 b199
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b208 : v 208 := u2x1 h.g46.c6578 (neg2 b279)
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b21 : v 21 := u3x2 h.g49.c6848 (neg2 b311) (neg2 b208)
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  exact u5x5 h.g40.c5236 b10 b37 b158 (neg2 b208) b230

theorem d15916 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 4 ∨ ¬ v 266 ∨ v 22 ∨ ¬ v 74 ∨ v 72 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b71 : v 71 := u5x3 h.g12.c1427 b18 b21 b22 b72
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  exact u3x3 h.g29.c3810 (neg2 b207) (neg2 b84) b37

theorem d15917 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 199 ∨ v 85 ∨ v 30 ∨ v 22 ∨ v 178 ∨ ¬ v 20 ∨ v 70 ∨ ¬ v 74 ∨ ¬ v 2 ∨ v 72 ∨ v 127 ∨ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b42 : v 42 := u10x0 (d15914 v h) b4 b199 (neg2 b20) (neg2 b74) b127 b19 b18 (neg2 b69) (neg2 b225)
  have b29 : ¬ v 29 := u12x0 (d15916 v h) b4 (neg2 b266) b22 (neg2 b74) b72 (neg2 b27) b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b71 : v 71 := u5x3 h.g14.c1671 b26 b29 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b39 : ¬ v 39 := u4x3 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  exact u6x6 (d11343 v h) (neg2 b84) b250 b214 b178 b13 b39

theorem d15918 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 4 ∨ ¬ v 12 ∨ v 77 ∨ ¬ v 2 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d15919 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 72 ∨ v 127 ∨ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b4 : v 4 := u20x0 (d15917 v h) b199 b85 b30 b22 b178 (neg2 b20) b70 (neg2 b74) (neg2 b2) b72 b127 b43 (neg2 b27) b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b42 : v 42 := u5x2 h.g35.c4467 b18 b127 b199 b58
  have b46 : ¬ v 46 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d15920 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 127 ∨ v 43 ∨ v 19 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b44 : ¬ v 44 := u4x2 h.g3.c301 (neg2 b8) (neg2 b14) (neg2 b47)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b240 : ¬ v 240 := u5x4 h.g39.c5035 b20 b127 b44 b199
  exact u5x5 h.g36.c4555 b26 (neg2 b122) b168 b204 b240

theorem d15921 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 43 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b101 : v 101 := u11x0 (d15920 v h) b127 b43 b19 b26 b18 (neg2 b69) b79 b80 b123 (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b72 : v 72 := u13x1 (d15919 v h) (neg2 b101) b127 b43 (neg2 b27) b26 b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b120 : v 120 := u17x10 (d15777 v h) b127 (neg2 b42) b199 b43 (neg2 b12) b160 (neg2 b74) b77 (neg2 b72) (neg2 b69) b26 b159 (neg2 b3) b80 b118 (neg2 b225)
  have b4 : ¬ v 4 := u4x0 h.g3.c291 (neg2 b12) (neg2 b42) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b5 : v 5 := u19x6 (d15909 v h) b43 b22 b196 b160 b155 b119 (neg2 b106) (neg2 b2) b41 b121 b157 b162 b234 b198 b154 (neg2 b69) b33 (neg2 b225)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  exact u13x13 (d15430 v h) (neg2 b83) b36 b34 b190 b226 b8 b227 b191 b155 b193 b229 b157 b154

theorem d15922 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 4 ∨ v 267 ∨ v 154 ∨ v 124 ∨ v 155 ∨ v 261 ∨ v 43 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u10x10 (d15749 v h) b261 b125 b155 b124 b267 b43 b156 b154 b123 b6

theorem d15923 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ v 70 ∨ v 26 ∨ v 18 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b29 : v 29 := u5x1 h.g14.c1653 b26 b70 b71 b72
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d15924 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 154 ∨ v 199 ∨ ¬ v 12 ∨ v 124 ∨ v 155 ∨ v 77 ∨ v 73 ∨ ¬ v 2 ∨ ¬ v 127 ∨ v 43 ∨ v 18 ∨ v 79 ∨ v 80 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b4 : v 4 := u10x1 (d15922 v h) (neg2 b71) b267 b154 b124 b155 b261 b43 b123 b6
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b156 : v 156 := u10x6 (d15749 v h) b261 b125 b155 b124 b267 b43 b154 b123 b6
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b34 : v 34 := u5x1 h.g35.c4512 b18 (neg2 b158) b199 b58
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  exact u5x5 h.g16.c1943 b35 b73 b38 b75 (neg2 b84)

theorem d15925 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 127 ∨ v 43 ∨ v 19 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : ¬ v 71 := u16x0 (d15924 v h) b154 b199 (neg2 b12) b124 b155 b77 b73 (neg2 b2) (neg2 b127) b43 b18 b79 b80 b123 b6
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b42 : ¬ v 42 := u8x3 (d15787 v h) (neg2 b157) b73 b18 (neg2 b12) b75 (neg2 b2) (neg2 b72)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b59 : v 59 := u5x4 h.g37.c4738 b6 (neg2 b127) b43 b194
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b60 : v 60 := u5x0 h.g21.c2989 b77 (neg2 b94) b79 b80
  exact u4x4 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59) (neg2 b60)

theorem d15926 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b127 : v 127 := u9x0 (d15921 v h) b43 (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b101 : ¬ v 101 := u10x0 (d15925 v h) (neg2 b127) b43 b19 b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b155 : v 155 := u10x2 (d15749 v h) b261 b125 b124 b267 b43 b156 b154 b123 b6
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  exact u3x3 h.g25.c3468 (neg2 b155) (neg2 b70) b4

theorem d15927 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 4 ∨ v 22 ∨ v 70 ∨ ¬ v 74 ∨ v 72 ∨ v 127 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b29 : ¬ v 29 := u12x0 (d15916 v h) b4 (neg2 b266) b22 (neg2 b74) b72 (neg2 b27) b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c549 (neg2 b27) (neg2 b31) (neg2 b43)
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b216 : ¬ v 216 := u3x1 h.g55.c7397 (neg2 b377) b47
  have b252 : ¬ v 252 := u5x4 h.g43.c5929 b23 b127 b47 b199
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15928 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 377 ∨ ¬ v 88 ∨ v 228 ∨ v 120 ∨ v 226 ∨ ¬ v 20 ∨ v 227 ∨ v 119 ∨ v 265 ∨ v 18 ∨ ¬ v 3 ∨ v 118 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c442 (neg2 b20) (neg2 b24) (neg2 b44)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d15929 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 22 ∨ v 70 ∨ v 72 ∨ v 26 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b23 : v 23 := u5x3 h.g13.c1433 b18 b21 b22 b72
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  exact u4x4 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

theorem d15930 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 22 ∨ ¬ v 20 ∨ v 70 ∨ ¬ v 74 ∨ ¬ v 2 ∨ v 72 ∨ v 127 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u9x0 (d15929 v h) b22 b70 b72 b26 b18 (neg2 b3) (neg2 b25) (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b199 : v 199 := u15x0 (d15927 v h) b4 b22 b70 (neg2 b74) b72 b127 (neg2 b43) (neg2 b27) b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b5 : v 5 := u4x0 (d15761 v h) (neg2 b199) b10 (neg2 b225)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u14x14 (d15928 v h) b42 (neg2 b377) (neg2 b88) b228 b120 b226 (neg2 b20) b227 b119 b265 b18 (neg2 b3) b118 (neg2 b17)

theorem d15931 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 12 ∨ v 77 ∨ ¬ v 2 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b46 : ¬ v 46 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d15932 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 72 ∨ v 127 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b4 : v 4 := u16x0 (d15930 v h) b22 (neg2 b20) b70 (neg2 b74) (neg2 b2) b72 b127 (neg2 b43) (neg2 b27) b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b42 : ¬ v 42 := u7x0 (d15931 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b50 : v 50 := u5x3 h.g35.c4473 b18 b127 b42 b58
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15933 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 127 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b101 : ¬ v 101 := u13x0 (d15932 v h) b72 b127 (neg2 b43) (neg2 b27) b26 b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b42 : ¬ v 42 := u7x2 (d15798 v h) (neg2 b5) (neg2 b43) b12 (neg2 b30) (neg2 b27) (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  exact u22x22 (d15898 v h) (neg2 b5) b29 b78 (neg2 b7) (neg2 b2) b42 b127 (neg2 b43) b378 b322 b350 b376 b348 b320 b85 b20 b4 b18 (neg2 b69) b79 b80 b6

theorem d15934 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 121 ∨ v 4 ∨ ¬ v 20 ∨ ¬ v 106 ∨ ¬ v 2 ∨ v 162 ∨ v 127 ∨ v 41 ∨ ¬ v 43 ∨ v 19 ∨ v 18 ∨ ¬ v 69 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b42 : v 42 := u10x0 (d15914 v h) b4 b199 (neg2 b20) (neg2 b74) b127 b19 b18 (neg2 b69) (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  exact u3x3 h.g26.c3512 (neg2 b161) (neg2 b83) b35

theorem d15935 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 229 ∨ v 121 ∨ v 157 ∨ v 226 ∨ v 22 ∨ v 160 ∨ ¬ v 20 ∨ v 227 ∨ v 119 ∨ v 162 ∨ v 265 ∨ v 41 ∨ v 18 ∨ ¬ v 69 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b156 : v 156 := u9x4 (d15783 v h) b261 b157 b265 b22 b154 b322 b320 b6
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c441 (neg2 b20) (neg2 b23) (neg2 b44)
  exact u5x5 h.g43.c5850 b14 b122 b47 (neg2 b216) b230

theorem d15936 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 22 ∨ ¬ v 20 ∨ ¬ v 72 ∨ v 127 ∨ v 41 ∨ ¬ v 43 ∨ v 19 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b199 : v 199 := u15x0 (d15934 v h) b121 b4 (neg2 b20) (neg2 b106) (neg2 b2) b162 b127 b41 (neg2 b43) b19 b18 (neg2 b69) b33 (neg2 b225)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b42 : v 42 := u17x0 (d15935 v h) b229 b121 b157 b226 b22 b160 (neg2 b20) b227 b119 b162 b265 b41 b18 (neg2 b69) b118 (neg2 b225)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b10 : v 10 := u4x2 (d15761 v h) b5 (neg2 b199) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b24 : v 24 := u5x4 h.g12.c1411 b18 b21 b70 b71
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  exact u4x4 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d15937 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : v 43 := u8x0 (d15926 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u12x0 (d15933 v h) b127 (neg2 b43) (neg2 b27) b26 b18 (neg2 b69) b79 b80 (neg2 b25) b81 (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b4 : v 4 := u14x0 (d15936 v h) b22 (neg2 b20) (neg2 b72) b127 b41 (neg2 b43) b19 b26 b18 (neg2 b69) (neg2 b25) b33 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b42 : ¬ v 42 := u7x0 (d15931 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b50 : v 50 := u5x3 h.g35.c4473 b18 b127 b42 b58
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15938 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 226 ∨ v 4 ∨ v 72 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 3 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u7x0 (d15855 v h) (neg2 b43) (neg2 b88) b120 b119 (neg2 b5) b118
  have b10 : ¬ v 10 := u9x0 (d15929 v h) b22 b70 b72 b26 b18 (neg2 b3) (neg2 b25) (neg2 b17)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c439 (neg2 b20) (neg2 b44) (neg2 b45)
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  have b23 : v 23 := u5x3 h.g13.c1433 b18 b21 b22 b72
  exact u4x4 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

theorem d15939 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 72 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b127 : v 127 := u8x0 (d15937 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b43 : v 43 := u8x0 (d15926 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b74 : ¬ v 74 := u15x0 (d15938 v h) b226 b4 b72 (neg2 b5) (neg2 b43) (neg2 b27) b26 b18 (neg2 b3) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b34 : ¬ v 34 := u19x1 (d15758 v h) (neg2 b2) (neg2 b84) (neg2 b5) (neg2 b88) b23 b161 b197 b233 b78 (neg2 b107) b160 b196 (neg2 b43) (neg2 b69) b41 b80 b33 (neg2 b225)
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d15940 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 4 ∨ ¬ v 158 ∨ ¬ v 5 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 43 ∨ v 26 ∨ v 18 ∨ ¬ v 3 ∨ v 79 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b34 : v 34 := u5x1 h.g36.c4593 b26 (neg2 b158) b204 b58
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  exact u5x5 h.g17.c2023 b36 b77 b38 b79 b80

theorem d15941 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b127 : v 127 := u8x0 (d15937 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b43 : v 43 := u8x0 (d15926 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : v 4 := u9x0 (d15939 v h) b72 (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b74 : ¬ v 74 := u18x0 (d15940 v h) (neg2 b4) (neg2 b158) (neg2 b5) b378 b322 b350 b376 b348 b320 b85 (neg2 b43) b26 b18 (neg2 b3) b79 b80 (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b2 : ¬ v 2 := u4x0 h.g0.c9 (neg2 b7) (neg2 b4) (neg2 b8)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d15942 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : v 43 := u8x0 (d15926 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b127 : v 127 := u8x0 (d15937 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b72 : v 72 := u8x0 (d15941 v h) (neg2 b27) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b4 : ¬ v 4 := u18x1 (d15940 v h) (neg2 b74) (neg2 b158) (neg2 b5) b378 b322 b350 b376 b348 b320 b85 (neg2 b43) b26 b18 (neg2 b3) b79 b80 (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b265 : v 265 := u17x11 (d15935 v h) b42 b229 b121 b157 b226 b22 b160 (neg2 b20) b227 b119 b162 b41 b18 (neg2 b69) b118 (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d15943 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 20 ∨ v 26 ∨ v 18 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b77 : v 77 := u5x1 h.g13.c1445 b20 (neg2 b74) b79 b80
  exact u3x3 h.g22.c3097 (neg2 b101) (neg2 b77) b26

theorem d15944 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 168 ∨ v 127 ∨ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 7 ∨ v 74 ∨ ¬ v 8 ∨ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b42 : v 42 := u14x0 (d15747 v h) b87 b101 b227 b119 b226 b43 b120 b228 b378 b376 b85 b118 b6
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b58 : ¬ v 58 := u11x9 (d12890 v h) (neg2 b7) (neg2 b8) b127 (neg2 b88) b20 (neg2 b261) b26 b120 b118 (neg2 b70)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b204 : v 204 := u5x3 h.g36.c4557 b26 (neg2 b122) b168 b58
  exact u9x9 (d14880 v h) b44 (neg2 b204) b378 b322 b350 b376 b348 b320 b85

theorem d15945 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 74 ∨ v 27 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d15946 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 267 ∨ v 43 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 7 ∨ v 74 ∨ ¬ v 8 ∨ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b4 : v 4 := u21x0 (d15944 v h) b168 b127 b43 b378 b322 b350 b376 b348 b320 b85 (neg2 b7) b74 (neg2 b8) b27 b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : ¬ v 2 := u4x0 h.g0.c9 (neg2 b7) (neg2 b4) (neg2 b8)
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d15947 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 10 ∨ v 29 ∨ v 41 ∨ ¬ v 7 ∨ v 74 ∨ ¬ v 8 ∨ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : v 127 := u20x0 (d15946 v h) b267 b43 b378 b322 b350 b376 b348 b320 b85 (neg2 b7) b74 (neg2 b8) b27 b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15948 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 265 ∨ v 229 ∨ v 121 ∨ v 193 ∨ v 190 ∨ v 226 ∨ v 154 ∨ v 74 ∨ v 27 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  exact u4x4 h.g34.c4365 b122 b158 b194 b230

theorem d15949 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 27 ∨ v 26 ∨ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b74 : ¬ v 74 := u6x0 (d15943 v h) b20 b26 b18 b79 b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b43 : v 43 := u14x0 (d15947 v h) b10 b29 b41 (neg2 b7) b74 (neg2 b8) b27 b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b76 : v 76 := u8x0 (d15945 v h) (neg2 b77) (neg2 b70) b74 b27 (neg2 b69) (neg2 b25) b6
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b4 : v 4 := u15x0 (d15948 v h) b265 b229 b121 b193 b190 b226 b154 b74 b27 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c9 (neg2 b7) (neg2 b4) (neg2 b8)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b5 : v 5 := u4x2 (d15569 v h) b2 b18 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b22 : v 22 := u9x3 (d15783 v h) b261 b157 b265 b156 b154 b322 b320 b6
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b19 : ¬ v 19 := u4x0 h.g5.c435 (neg2 b21) (neg2 b43) (neg2 b45)
  have b72 : v 72 := u5x4 h.g14.c1644 b26 (neg2 b77) b30 b71
  exact u5x5 (d15697 v h) (neg2 b70) (neg2 b72) (neg2 b69) b19 b6

theorem d15950 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u7x0 (d15913 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d15942 v h) b18 (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b8 : v 8 := u6x2 (d15256 v h) b80 (neg2 b69) b79 b105 b27
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b74 : ¬ v 74 := u6x0 (d15943 v h) b20 b26 b18 b79 b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b43 : v 43 := u14x0 (d15947 v h) b10 b29 b41 (neg2 b7) b74 (neg2 b8) b27 b26 b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b265 : v 265 := u10x0 (d15949 v h) b27 b26 b18 (neg2 b69) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d15951 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d15952 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15953 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 43 ∨ v 265 ∨ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : v 78 := u5x2 h.g11.c1219 b8 (neg2 b69) b79 b80
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b20 : v 20 := u5x1 (d15522 v h) (neg2 b101) b111 b8 b105
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b58 : ¬ v 58 := u7x0 (d15951 v h) (neg2 b20) b77 (neg2 b2) (neg2 b18) b79 b80
  have b50 : ¬ v 50 := u7x0 (d15952 v h) (neg2 b20) b77 (neg2 b2) (neg2 b18) b79 b80
  have b42 : v 42 := u5x2 h.g36.c4581 b26 (neg2 b122) b50 b58
  have b44 : ¬ v 44 := u4x3 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d15954 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 127 ∨ ¬ v 74 ∨ v 19 ∨ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u9x0 (d15953 v h) b43 b265 b26 (neg2 b18) (neg2 b69) b79 b80 (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b77 : v 77 := u5x1 h.g13.c1445 b20 (neg2 b74) b79 b80
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g3.c301 (neg2 b8) (neg2 b14) (neg2 b44) (neg2 b47)

theorem d15955 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 26 ∨ ¬ v 18 ∨ v 105 ∨ ¬ v 69 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : v 78 := u5x2 h.g11.c1219 b8 (neg2 b69) b79 b80
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b20 : v 20 := u5x1 (d15522 v h) (neg2 b101) b111 b8 b105
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b58 : ¬ v 58 := u7x0 (d15951 v h) (neg2 b20) b77 (neg2 b2) (neg2 b18) b79 b80
  have b50 : ¬ v 50 := u7x0 (d15952 v h) (neg2 b20) b77 (neg2 b2) (neg2 b18) b79 b80
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b44 : ¬ v 44 := u4x3 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d15956 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 277 ∨ v 265 ∨ v 22 ∨ v 12 ∨ ¬ v 30 ∨ v 10 ∨ ¬ v 27 ∨ v 4 ∨ ¬ v 69 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b5 : v 5 := u4x2 (d15559 v h) (neg2 b267) b10 (neg2 b225)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6591 (neg2 b280) b12
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d15957 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 41 ∨ ¬ v 43 ∨ v 265 ∨ v 161 ∨ ¬ v 7 ∨ v 101 ∨ ¬ v 21 ∨ v 160 ∨ v 20 ∨ v 26 ∨ ¬ v 18 ∨ v 159 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b5 : v 5 := u8x6 (d15566 v h) (neg2 b162) b41 (neg2 b21) (neg2 b18) b101 b33 (neg2 b225)
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d15958 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b18 : v 18 := u6x0 (d15950 v h) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b77 : v 77 := u5x1 h.g13.c1445 b20 (neg2 b74) b79 b80
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b43 : v 43 := u11x0 (d15954 v h) b127 (neg2 b74) b19 b26 (neg2 b18) (neg2 b69) b79 b80 b123 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b261 : ¬ v 261 := u15x0 (d15957 v h) b41 (neg2 b43) b265 b161 (neg2 b7) b101 (neg2 b21) b160 b20 b26 (neg2 b18) b159 b33 (neg2 b225)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b277 : v 277 := u11x1 (d15956 v h) b261 b265 b22 b12 (neg2 b30) b10 (neg2 b27) b4 (neg2 b69) (neg2 b225)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b136 : v 136 := u2x1 h.g46.c6562 (neg2 b277)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b5 : v 5 := u4x2 (d15559 v h) (neg2 b267) b10 (neg2 b225)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d15959 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b18 : v 18 := u6x0 (d15950 v h) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b77 : v 77 := u5x1 h.g13.c1445 b20 (neg2 b74) b79 b80
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b127 : v 127 := u8x0 (d15958 v h) (neg2 b74) (neg2 b27) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b277 : ¬ v 277 := u3x0 h.g46.c6565 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b265 : v 265 := u11x2 (d15956 v h) b261 b277 b22 b12 (neg2 b30) b10 (neg2 b27) b4 (neg2 b69) (neg2 b225)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u3x3 h.g45.c6516 (neg2 b271) (neg2 b208) b29

theorem d15960 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 277 ∨ v 22 ∨ v 12 ∨ ¬ v 30 ∨ v 76 ∨ v 73 ∨ ¬ v 21 ∨ v 41 ∨ ¬ v 7 ∨ v 161 ∨ v 74 ∨ ¬ v 27 ∨ ¬ v 8 ∨ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b261 : v 261 := u11x0 (d15956 v h) b277 b265 b22 b12 (neg2 b30) b10 (neg2 b27) b4 (neg2 b69) (neg2 b225)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b43 : ¬ v 43 := u15x2 (d15957 v h) (neg2 b261) b41 b265 b161 (neg2 b7) b101 (neg2 b21) b160 b20 b26 (neg2 b18) b159 b33 (neg2 b225)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b44 : ¬ v 44 := u4x2 h.g3.c301 (neg2 b8) (neg2 b14) (neg2 b47)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u9x9 (d14880 v h) b44 (neg2 b204) b378 b322 b350 b376 b348 b320 b85

theorem d15961 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b18 : v 18 := u6x0 (d15950 v h) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b74 : ¬ v 74 := u7x0 (d15959 v h) (neg2 b27) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b265 : v 265 := u19x0 (d15960 v h) b277 b22 b12 (neg2 b30) b76 b73 (neg2 b21) b41 (neg2 b7) b161 b74 (neg2 b27) (neg2 b8) b26 (neg2 b18) (neg2 b69) b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15962 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 20 ∨ v 26 ∨ v 105 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : ¬ v 74 := u5x2 h.g13.c1445 b20 b77 b79 b80
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d15963 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 127 ∨ ¬ v 5 ∨ ¬ v 74 ∨ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b101 : ¬ v 101 := u6x0 (d15962 v h) b20 b26 b105 b79 b80
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b19 : v 19 := u11x3 (d15954 v h) b43 b127 (neg2 b74) b26 (neg2 b18) (neg2 b69) b79 b80 b123 (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u3x3 (d12717 v h) (neg2 b163) b261 b6

theorem d15964 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 5 ∨ ¬ v 74 ∨ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b101 : ¬ v 101 := u6x0 (d15962 v h) b20 b26 b105 b79 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b43 : v 43 := u11x0 (d15963 v h) b127 (neg2 b5) (neg2 b74) b26 (neg2 b18) (neg2 b69) b79 b80 b123 (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c435 (neg2 b21) (neg2 b43) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b76 : ¬ v 76 := u12x0 (d15215 v h) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159
  have b261 : ¬ v 261 := u15x0 (d15957 v h) b41 (neg2 b43) b265 b161 (neg2 b7) b101 (neg2 b21) b160 b20 b26 (neg2 b18) b159 b33 (neg2 b225)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b235 : ¬ v 235 := u3x1 h.g46.c6589 (neg2 b280) b6
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b55 : v 55 := u5x3 h.g43.c5916 b23 b127 b163 b235
  exact u4x4 h.g4.c329 (neg2 b8) (neg2 b14) (neg2 b52) (neg2 b55)

theorem d15965 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 29 ∨ v 10 ∨ ¬ v 77 ∨ v 27 ∨ v 28 ∨ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  exact u5x5 h.g47.c6660 (neg2 b77) b285 b286 b287 b288

theorem d15966 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 127 ∨ v 27 ∨ v 26 ∨ ¬ v 18 ∨ ¬ v 69 ∨ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b101 : ¬ v 101 := u6x0 (d15962 v h) b20 b26 b105 b79 b80
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b5 : v 5 := u12x10 (d15567 v h) (neg2 b74) b160 (neg2 b77) b79 b101 b80 (neg2 b8) b27 b33 (neg2 b3) (neg2 b225)
  exact u10x10 (d15964 v h) b127 (neg2 b5) (neg2 b74) b26 (neg2 b18) (neg2 b69) b79 b80 b33 (neg2 b225)

theorem d15967 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 76 ∨ v 265 ∨ ¬ v 107 ∨ ¬ v 21 ∨ v 41 ∨ v 101 ∨ ¬ v 18 ∨ v 159 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b5 : v 5 := u8x6 (d15566 v h) (neg2 b162) b41 (neg2 b21) (neg2 b18) b101 b33 (neg2 b225)
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d15968 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 43 ∨ ¬ v 76 ∨ v 10 ∨ ¬ v 21 ∨ v 78 ∨ ¬ v 70 ∨ v 195 ∨ v 105 ∨ v 79 ∨ v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : v 5 := u4x2 (d15559 v h) (neg2 b267) b10 (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c435 (neg2 b21) (neg2 b43) (neg2 b45)
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  exact u3x3 h.g29.c3750 (neg2 b198) (neg2 b76) b19

theorem d15969 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b18 : v 18 := u6x0 (d15950 v h) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b27 : ¬ v 27 := u6x0 (d15961 v h) (neg2 b69) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15962 v h) b20 b26 b105 b79 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b127 : ¬ v 127 := u8x0 (d15965 v h) b29 b10 (neg2 b77) b27 b28 b26 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b74 : ¬ v 74 := u10x0 (d15966 v h) b127 b27 b26 (neg2 b18) (neg2 b69) b79 b80 b33 (neg2 b225)
  have b76 : v 76 := u8x0 (d15945 v h) (neg2 b77) (neg2 b70) b74 b27 (neg2 b69) (neg2 b25) b6
  have b43 : v 43 := u11x0 (d15967 v h) (neg2 b76) b265 (neg2 b107) (neg2 b21) b41 b101 (neg2 b18) b159 b33 (neg2 b225)
  have b267 : ¬ v 267 := u12x0 (d15968 v h) (neg2 b43) (neg2 b76) b10 (neg2 b21) b78 (neg2 b70) b195 b105 b79 b80 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b161 : v 161 := u15x4 (d15957 v h) (neg2 b261) b41 (neg2 b43) b265 (neg2 b7) b101 (neg2 b21) b160 b20 b26 (neg2 b18) b159 b33 (neg2 b225)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15970 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b72 : v 72 := u9x0 (d15737 v h) b69 (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b43 : v 43 := u16x0 (d15739 v h) (neg2 b72) b155 b119 b160 b196 b124 b106 b74 (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b25) b81 (neg2 b225)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b5 : v 5 := u16x0 (d15735 v h) b42 b155 b119 b160 b196 b106 (neg2 b26) b19 b378 b376 b85 (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b14 : v 14 := u5x0 h.g43.c5850 b122 b47 (neg2 b216) b230
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  have b283 : ¬ v 283 := u3x0 h.g47.c6617 (neg2 b216) b23
  have b235 : v 235 := u5x4 h.g43.c5967 b23 b39 b163 (neg2 b216)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6622 (neg2 b284) (neg2 b235) b19

theorem d15971 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 18 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  exact u6x6 (d15871 v h) b18 b71 b72 b3 (neg2 b25) (neg2 b225)

theorem d15972 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 77 ∨ v 20 ∨ v 27 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b78 : v 78 := u8x2 (d15247 v h) b80 b8 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b133 : ¬ v 133 := u3x0 h.g24.c3329 (neg2 b78) b29
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d15973 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 43 ∨ v 120 ∨ v 228 ∨ v 71 ∨ v 195 ∨ v 265 ∨ v 4 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b154 : v 154 := u8x2 (d15523 v h) (neg2 b267) b157 b155 b196 b43 b198 b195
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d15974 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 77 ∨ v 127 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u13x0 (d15973 v h) b43 b120 b228 b71 b195 b265 b4 (neg2 b26) b69 (neg2 b25) b118 (neg2 b225)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b41 : ¬ v 41 := u7x0 (d15870 v h) b18 b71 b72 b69 (neg2 b25) (neg2 b17)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b216 : ¬ v 216 := u3x1 h.g55.c7397 (neg2 b377) b47
  have b252 : ¬ v 252 := u5x4 h.g43.c5929 b23 b127 b47 b199
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15975 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 199 ∨ ¬ v 43 ∨ v 195 ∨ v 105 ∨ v 18 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d15976 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 77 ∨ v 127 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b43 : v 43 := u10x0 (d15974 v h) (neg2 b77) b127 b27 (neg2 b3) (neg2 b26) b69 (neg2 b25) b118 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b41 : ¬ v 41 := u9x0 (d15975 v h) (neg2 b199) (neg2 b43) b195 b105 b18 b69 (neg2 b25) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b235 : v 235 := u7x2 (d15236 v h) b127 b23 b163 (neg2 b31) b18 (neg2 b26)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b144 : ¬ v 144 := u3x1 h.g48.c6800 (neg2 b305) b14
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b223 : v 223 := u6x3 (d15332 v h) (neg2 b88) b33 b115 b41 (neg2 b225)
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u2x2 h.g30.c3905 (neg2 b223) b95

theorem d15977 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 127 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b43 : v 43 := u10x0 (d15974 v h) (neg2 b77) b127 b27 (neg2 b3) (neg2 b26) b69 (neg2 b25) b118 (neg2 b225)
  have b261 : v 261 := u8x0 (d15976 v h) (neg2 b77) b127 (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b35 : v 35 := u5x1 h.g38.c4843 b27 (neg2 b163) b51 b59
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  exact u4x4 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43) (neg2 b46)

theorem d15978 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 224 ∨ v 116 ∨ v 76 ∨ ¬ v 162 ∨ ¬ v 2 ∨ v 27 ∨ ¬ v 26 ∨ v 101 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b29 : ¬ v 29 := u9x1 (d15276 v h) b116 b68 b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  exact u5x5 h.g15.c1740 b27 b29 b74 b31 b76

theorem d15979 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ v 43 ∨ v 20 ∨ v 127 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15977 v h) b127 (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b5 : v 5 := u12x0 (d15978 v h) b224 b116 b76 (neg2 b162) (neg2 b2) b27 (neg2 b26) b101 (neg2 b25) b33 (neg2 b225)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b235 : v 235 := u5x4 h.g39.c5034 b20 b127 b44 b199
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b132 : v 132 := u5x1 h.g37.c4782 b27 (neg2 b163) b204 (neg2 b235)
  exact u5x5 h.g24.c3324 (neg2 b132) b128 b129 b130 b131

theorem d15980 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ ¬ v 78 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b29 : v 29 := u5x1 h.g15.c1743 b27 (neg2 b78) b75 b76
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d15981 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 121 ∨ ¬ v 75 ∨ v 76 ∨ v 231 ∨ ¬ v 5 ∨ v 43 ∨ v 20 ∨ v 41 ∨ v 127 ∨ v 155 ∨ v 27 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 26 ∨ v 160 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b31 : ¬ v 31 := u9x2 (d15238 v h) b127 b235 (neg2 b42) (neg2 b26) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u7x7 (d15293 v h) b265 b10 b21 b7 b18 b27 b276

theorem d15982 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 19 ∨ ¬ v 84 ∨ v 202 ∨ v 238 ∨ v 200 ∨ v 236 ∨ ¬ v 163 ∨ ¬ v 22 ∨ v 237 ∨ v 201 ∨ v 77 ∨ v 27 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u5x5 h.g38.c4835 b27 b35 (neg2 b163) b204 b240

theorem d15983 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 200 ∨ v 236 ∨ v 190 ∨ v 226 ∨ v 231 ∨ ¬ v 5 ∨ v 43 ∨ v 20 ∨ v 77 ∨ v 127 ∨ v 27 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 26 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b75 : v 75 := u8x0 (d15980 v h) b76 (neg2 b78) b27 (neg2 b3) (neg2 b70) (neg2 b25) b6
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b19 : v 19 := u18x0 (d15981 v h) (neg2 b121) (neg2 b75) b76 b231 (neg2 b5) b43 b20 b41 b127 b155 b27 (neg2 b3) b74 (neg2 b26) b160 (neg2 b25) (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b36 : v 36 := u15x0 (d15982 v h) (neg2 b19) (neg2 b84) b202 b238 b200 b236 (neg2 b163) (neg2 b22) b237 b201 b77 b27 b79 b80
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u5x5 h.g37.c4763 b6 b35 b43 b194 b230

theorem d15984 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 76 ∨ v 231 ∨ ¬ v 5 ∨ v 43 ∨ v 20 ∨ v 41 ∨ v 127 ∨ v 119 ∨ v 27 ∨ ¬ v 26 ∨ v 160 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b42 : v 42 := u9x1 (d15728 v h) (neg2 b163) b121 b162 b119 b160 b159 b118 b6
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b31 : ¬ v 31 := u9x2 (d15238 v h) b127 b235 (neg2 b42) (neg2 b26) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b271 : ¬ v 271 := u3x0 h.g46.c6518 (neg2 b216) b31
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  exact u2x2 h.g45.c6496 (neg2 b269) b132

theorem d15985 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 7 ∨ v 11 ∨ v 75 ∨ v 313 ∨ ¬ v 266 ∨ ¬ v 8 ∨ ¬ v 78 ∨ v 265 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b16 : v 16 := u5x4 h.g11.c1176 b6 b10 (neg2 b70) b75
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b29 : v 29 := u5x1 h.g15.c1745 b27 (neg2 b78) b75 b32
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b316 : ¬ v 316 := u3x0 h.g49.c6891 (neg2 b256) b32
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d15986 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 20 ∨ v 127 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15977 v h) b127 (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b105 : v 105 := u9x0 (d15979 v h) b43 b20 b127 (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b236 : ¬ v 236 := u3x0 h.g31.c3991 (neg2 b73) b20
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b76 : v 76 := u21x0 (d15983 v h) b200 b236 b190 b226 b231 (neg2 b5) b43 b20 b77 b127 b27 (neg2 b3) b74 (neg2 b26) (neg2 b70) b79 b80 (neg2 b25) b118 (neg2 b225)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b19 : v 19 := u15x0 (d15984 v h) (neg2 b76) b231 (neg2 b5) b43 b20 b41 b127 b119 b27 (neg2 b26) b160 (neg2 b25) b118 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b10 : v 10 := u14x0 (d15985 v h) (neg2 b7) b11 b75 b313 (neg2 b266) (neg2 b8) (neg2 b78) b265 b27 (neg2 b3) (neg2 b70) (neg2 b25) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : ¬ v 308 := u3x0 h.g49.c6825 (neg2 b256) b16
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d15987 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 5 ∨ ¬ v 8 ∨ v 265 ∨ v 27 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 26 ∨ ¬ v 70 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b7 : v 7 := u7x3 (d15293 v h) b265 b10 b21 b18 b27 b276
  have b14 : v 14 := u5x3 h.g11.c1180 b6 b10 (neg2 b70) b76
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d15988 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 154 ∨ ¬ v 8 ∨ v 265 ∨ v 27 ∨ ¬ v 3 ∨ v 74 ∨ ¬ v 26 ∨ ¬ v 70 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b76 : v 76 := u11x0 (d15987 v h) b5 (neg2 b8) b265 b27 (neg2 b3) b74 (neg2 b26) (neg2 b70) (neg2 b25) (neg2 b225)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b158 : ¬ v 158 := u6x2 (d12146 v h) b18 b154 (neg2 b76) b155 (neg2 b75)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d15989 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 16 ∨ ¬ v 24 ∨ ¬ v 220 ∨ v 307 ∨ v 122 ∨ ¬ v 43 ∨ ¬ v 22 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b48 : ¬ v 48 := u4x3 h.g5.c447 (neg2 b22) (neg2 b24) (neg2 b46)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b230 : v 230 := u5x4 h.g44.c6175 b16 b122 b48 (neg2 b220)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d15990 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 71 ∨ v 156 ∨ ¬ v 43 ∨ ¬ v 22 ∨ ¬ v 5 ∨ v 154 ∨ v 378 ∨ v 376 ∨ v 265 ∨ v 4 ∨ ¬ v 3 ∨ v 18 ∨ v 69 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b46 : ¬ v 46 := u11x0 (d15989 v h) b16 (neg2 b24) (neg2 b220) b307 b122 (neg2 b43) (neg2 b22) (neg2 b5) b4 (neg2 b70)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b15 : ¬ v 15 := u7x6 (d7557 v h) b71 b72 b18 b2 b69 (neg2 b24)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6552 (neg2 b275) (neg2 b220) b15

theorem d15991 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 75 ∨ ¬ v 43 ∨ ¬ v 22 ∨ ¬ v 5 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 265 ∨ v 4 ∨ ¬ v 3 ∨ v 18 ∨ v 69 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b122 : v 122 := u15x0 (d15990 v h) b71 b156 (neg2 b43) (neg2 b22) (neg2 b5) b154 b378 b376 b265 b4 (neg2 b3) b18 b69 (neg2 b225)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b88 : ¬ v 88 := u7x2 (d15855 v h) (neg2 b122) (neg2 b43) b120 b119 (neg2 b5) b118
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b161 : v 161 := u7x4 (d15213 v h) b88 b156 b155 b160 b18 b85
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d15992 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 43 ∨ ¬ v 22 ∨ ¬ v 5 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 78 ∨ v 127 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b75 : v 75 := u8x0 (d15980 v h) b76 (neg2 b78) b27 (neg2 b3) (neg2 b70) (neg2 b25) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b71 : v 71 := u15x0 (d15991 v h) (neg2 b75) (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b199 : v 199 := u12x0 (d15849 v h) (neg2 b43) (neg2 b26) b18 b127 (neg2 b5) b160 b233 b161 b159 (neg2 b25) b6
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b122 : ¬ v 122 := u7x0 (d15855 v h) (neg2 b43) (neg2 b88) b120 b119 (neg2 b5) b118
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b235 : v 235 := u7x2 (d15236 v h) b127 b23 b163 (neg2 b31) b18 (neg2 b26)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b333 : v 333 := u5x1 h.g51.c7058 (neg2 b71) b334 b335 b336
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : ¬ v 140 := u3x1 h.g51.c7032 (neg2 b333) b12
  exact u2x2 h.g48.c6794 (neg2 b305) b140

theorem d15993 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ ¬ v 43 ∨ ¬ v 22 ∨ ¬ v 5 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 265 ∨ v 4 ∨ ¬ v 3 ∨ v 18 ∨ v 69 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : ¬ v 75 := u15x1 (d15991 v h) b71 (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d15994 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 14 ∨ ¬ v 23 ∨ v 194 ∨ v 122 ∨ v 12 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  exact u4x4 h.g5.c446 (neg2 b22) (neg2 b23) (neg2 b46) (neg2 b47)

theorem d15995 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 226 ∨ v 229 ∨ v 157 ∨ ¬ v 43 ∨ ¬ v 22 ∨ v 154 ∨ v 350 ∨ v 348 ∨ v 265 ∨ v 4 ∨ ¬ v 3 ∨ v 18 ∨ ¬ v 70 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b230 : v 230 := u7x0 (d15994 v h) b14 (neg2 b23) b194 b122 b12 (neg2 b22)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b42 : v 42 := u3x2 h.g31.c3944 (neg2 b228) (neg2 b87)
  have b144 : ¬ v 144 := u3x1 h.g48.c6800 (neg2 b305) b14
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b59 : ¬ v 59 := u4x3 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b58)
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  exact u3x3 h.g53.c7219 (neg2 b356) (neg2 b199) b59

theorem d15996 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 127 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15977 v h) b127 (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b5 : v 5 := u12x0 (d15988 v h) b154 (neg2 b8) b265 b27 (neg2 b3) b74 (neg2 b26) (neg2 b70) (neg2 b25) b118 (neg2 b225)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b43 : v 43 := u8x0 (d15986 v h) b20 b127 (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b76 : v 76 := u16x0 (d15992 v h) (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 (neg2 b78) b127 b27 (neg2 b3) (neg2 b26) b69 (neg2 b25) b118 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b105 : v 105 := u14x0 (d15993 v h) (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b122 : v 122 := u15x0 (d15995 v h) b226 b229 b157 (neg2 b43) (neg2 b22) b154 b350 b348 b265 b4 (neg2 b3) b18 (neg2 b70) (neg2 b225)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b46 : v 46 := u7x1 (d13268 v h) b42 b87 b85 b71 b69 b101
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d15997 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15977 v h) b127 (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : v 20 := u7x0 (d15996 v h) b127 (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d15998 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 195 ∨ v 105 ∨ ¬ v 158 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b43 : v 43 := u13x1 (d15973 v h) (neg2 b158) b120 b228 b71 b195 b265 b4 (neg2 b26) b69 (neg2 b25) b118 (neg2 b225)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : ¬ v 41 := u9x0 (d15975 v h) (neg2 b199) (neg2 b43) b195 b105 b18 b69 (neg2 b25) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b22 : ¬ v 22 := u14x2 (d15993 v h) b105 (neg2 b43) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : v 72 := u5x4 h.g12.c1373 b18 b69 b22 b71
  exact u3x3 h.g26.c3484 (neg2 b157) (neg2 b72) b4

theorem d15999 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 43 ∨ v 132 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 158 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b8 : v 8 := u11x0 (d15972 v h) (neg2 b77) b20 b27 (neg2 b3) b74 (neg2 b70) b79 b80 (neg2 b25) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b78 : v 78 := u7x2 (d15557 v h) (neg2 b41) b79 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u11x0 (d15099 v h) b86 (neg2 b78) b74 (neg2 b77) b44 b20 b43 b27 (neg2 b41) (neg2 b25)
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b73 : ¬ v 73 := u6x5 (d12310 v h) b18 b157 (neg2 b75) b155 (neg2 b158)
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b76 : v 76 := u7x2 (d12129 v h) (neg2 b41) (neg2 b17) b74 (neg2 b19) b73 (neg2 b25)
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d16000 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 132 ∨ v 20 ∨ v 267 ∨ ¬ v 77 ∨ v 261 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b41 : ¬ v 41 := u15x0 (d15999 v h) b43 b132 b20 (neg2 b77) (neg2 b158) b27 (neg2 b3) (neg2 b26) b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b125 : v 125 := u10x1 (d15749 v h) b261 b155 b124 b267 b43 b156 b154 b123 b6
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b19 : v 19 := u3x2 h.g23.c3278 (neg2 b125) (neg2 b75)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d16001 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 75 ∨ v 71 ∨ v 159 ∨ v 195 ∨ v 231 ∨ v 18 ∨ v 69 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  exact u13x13 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123

theorem d16002 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 205 ∨ v 241 ∨ v 169 ∨ v 136 ∨ v 170 ∨ v 242 ∨ v 206 ∨ ¬ v 10 ∨ ¬ v 157 ∨ v 154 ∨ v 189 ∨ ¬ v 43 ∨ ¬ v 8 ∨ v 20 ∨ v 195 ∨ v 231 ∨ v 105 ∨ ¬ v 127 ∨ v 4 ∨ v 69 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b234 : ¬ v 234 := u10x0 (d15863 v h) (neg2 b43) b4 (neg2 b158) (neg2 b126) b72 (neg2 b5) b69 b154 b189
  have b198 : ¬ v 198 := u3x2 (d12328 v h) (neg2 b126) (neg2 b157)
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d16003 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 265 ∨ ¬ v 77 ∨ ¬ v 127 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b8 : v 8 := u11x0 (d15972 v h) (neg2 b77) b20 b27 (neg2 b3) b74 (neg2 b70) b79 b80 (neg2 b25) (neg2 b225)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b43 : v 43 := u16x0 (d16000 v h) b132 b20 b267 (neg2 b77) b261 (neg2 b5) b27 (neg2 b3) (neg2 b26) b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b41 : ¬ v 41 := u12x0 (d16001 v h) (neg2 b43) (neg2 b75) b71 b159 b195 b231 b18 b69 (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b73 : v 73 := u5x1 h.g10.c1117 b6 b74 b14 b76
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b78 : v 78 := u5x2 h.g13.c1469 b20 (neg2 b73) b23 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b136 : ¬ v 136 := u3x1 h.g45.c6467 (neg2 b265) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  have b19 : v 19 := u23x0 (d16002 v h) b205 b241 b169 b136 b170 b242 b206 (neg2 b10) (neg2 b157) b154 b189 (neg2 b43) (neg2 b8) b20 b195 b231 b105 (neg2 b127) b4 b69 b123 b6
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d16004 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 127 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b265 : v 265 := u11x0 (d15998 v h) b195 b105 (neg2 b158) (neg2 b5) (neg2 b3) (neg2 b26) b69 (neg2 b25) b118 (neg2 b225)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b20 : v 20 := u13x0 (d16003 v h) (neg2 b265) (neg2 b77) (neg2 b127) b27 (neg2 b3) (neg2 b26) b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b39 : v 39 := u5x1 h.g43.c5964 b23 b163 b199 b235
  exact u4x4 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d16005 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 22 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 158 ∨ v 333 ∨ v 305 ∨ ¬ v 5 ∨ v 27 ∨ v 4 ∨ ¬ v 3 ∨ v 18 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b105 : v 105 := u14x0 (d15993 v h) (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b75 : ¬ v 75 := u15x1 (d15991 v h) b71 (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b76 : v 76 := u8x1 (d15980 v h) b75 (neg2 b78) b27 (neg2 b3) (neg2 b70) (neg2 b25) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b122 : v 122 := u15x0 (d15995 v h) b226 b229 b157 (neg2 b43) (neg2 b22) b154 b350 b348 b265 b4 (neg2 b3) b18 (neg2 b70) (neg2 b225)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

end Cached8101.EightSquare
