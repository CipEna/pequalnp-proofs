import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup05

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9460 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 25 ∨ v 168 ∨ ¬ v 50 ∨ v 240 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  exact u5x5 h.g43.c5997 b31 b132 b168 b55 b240

theorem d9461 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b50 : v 50 := u8x0 (d9455 v h) b240 b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b17 : v 17 := u8x0 (d9457 v h) b240 b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b58 : v 58 := u17x0 (d9459 v h) b73 b340 b312 b311 b339 (neg2 b17) b298 (neg2 b50) b163 (neg2 b199) b310 b338 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b13 : ¬ v 13 := u8x0 (d9460 v h) (neg2 b25) b168 (neg2 b50) b240 b132 (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b95 : v 95 := u14x1 (d9376 v h) b19 b337 b281 b93 b310 b282 b338 (neg2 b58) (neg2 b235) (neg2 b199) b59 b105 (neg2 b2)
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d9462 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 199 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 235 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  exact u10x10 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5

theorem d9463 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 73 ∨ v 340 ∨ v 19 ∨ ¬ v 58 ∨ v 50 ∨ ¬ v 199 ∨ v 338 ∨ v 59 ∨ v 195 ∨ v 105 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d9464 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 204 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 50 ∨ ¬ v 199 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 7 ∨ ¬ v 235 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b74 : v 74 := u12x0 (d9463 v h) b73 b340 b19 (neg2 b58) b50 (neg2 b199) b338 b59 b195 b105 (neg2 b2)
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5668 b30 b132 b168 b204 b62

theorem d9465 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u7x0 (d9461 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b52 : v 52 := u8x2 (d9032 v h) (neg2 b158) (neg2 b240) b379 b351 b323 b50 b295
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b204 : ¬ v 204 := u5x3 h.g38.c4912 b7 b36 b153 (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b19 : v 19 := u15x0 (d9464 v h) b204 (neg2 b17) (neg2 b58) b50 (neg2 b199) b310 b282 b338 b366 b7 (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  exact u4x4 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25) (neg2 b27)

theorem d9466 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 58 ∨ ¬ v 17 ∨ ¬ v 50 ∨ v 163 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u5x5 h.g43.c5918 b23 b127 b163 b55 b63

theorem d9467 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : v 50 := u7x0 (d9465 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b17 : v 17 := u8x0 (d9385 v h) b19 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b58 : v 58 := u17x0 (d9459 v h) b73 b340 b312 b311 b339 (neg2 b17) b298 (neg2 b50) b163 (neg2 b199) b310 b338 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b13 : ¬ v 13 := u7x0 (d9466 v h) (neg2 b58) (neg2 b17) (neg2 b50) b163 (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b95 : v 95 := u14x1 (d9376 v h) b19 b337 b281 b93 b310 b282 b338 (neg2 b58) (neg2 b235) (neg2 b199) b59 b105 (neg2 b2)
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d9468 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 56 ∨ v 153 ∨ v 51 ∨ v 340 ∨ ¬ v 52 ∨ ¬ v 36 ∨ v 93 ∨ v 225 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 50 ∨ v 338 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b339 : v 339 := u11x6 (d9458 v h) b74 b93 (neg2 b57) b58 b73 b340 b338 b59 b105 (neg2 b1)
  have b55 : v 55 := u5x3 h.g19.c2582 b51 b73 b74 b56
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c665 (neg2 b36) (neg2 b52) (neg2 b55)
  exact u5x5 h.g43.c5805 b13 b39 b153 (neg2 b216) b225

theorem d9469 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 312 ∨ v 340 ∨ ¬ v 52 ∨ ¬ v 36 ∨ v 93 ∨ v 225 ∨ ¬ v 57 ∨ v 189 ∨ v 309 ∨ v 73 ∨ ¬ v 19 ∨ ¬ v 50 ∨ ¬ v 267 ∨ v 310 ∨ v 338 ∨ v 18 ∨ v 109 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b52)
  have b20 : ¬ v 20 := u4x1 h.g4.c406 (neg2 b19) (neg2 b35) (neg2 b36)
  have b56 : ¬ v 56 := u8x0 (d9061 v h) (neg2 b36) b189 b153 (neg2 b52) b225 (neg2 b50) (neg2 b2)
  have b74 : v 74 := u16x0 (d9468 v h) b56 b153 b51 b340 (neg2 b52) (neg2 b36) b93 b225 (neg2 b57) b73 (neg2 b50) b338 b59 (neg2 b2) (neg2 b1)
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b54 : v 54 := u5x2 h.g19.c2594 b51 b73 b75 b56
  exact u4x4 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50) (neg2 b54)

theorem d9470 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 93 ∨ v 225 ∨ ¬ v 57 ∨ v 189 ∨ v 309 ∨ v 73 ∨ ¬ v 19 ∨ ¬ v 50 ∨ ¬ v 240 ∨ v 163 ∨ ¬ v 267 ∨ v 310 ∨ v 338 ∨ v 18 ∨ v 109 ∨ ¬ v 235 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : ¬ v 20 := u4x1 h.g4.c406 (neg2 b19) (neg2 b35) (neg2 b36)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b51 : ¬ v 51 := u4x2 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b52)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b153 : v 153 := u21x0 (d9469 v h) b312 b340 (neg2 b52) (neg2 b36) b93 b225 (neg2 b57) b189 b309 b73 (neg2 b19) (neg2 b50) (neg2 b267) b310 b338 b18 b109 b59 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9471 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b19 : v 19 := u7x0 (d9467 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : v 50 := u7x0 (d9465 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b240 : v 240 := u7x0 (d9461 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b36 : ¬ v 36 := u20x0 (d9470 v h) b93 b225 (neg2 b57) b189 b309 b73 (neg2 b19) (neg2 b50) (neg2 b240) b163 (neg2 b267) b310 b338 b18 b109 (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b44 : v 44 := u5x2 h.g38.c4927 b7 b36 b189 (neg2 b240)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b35) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b204 : v 204 := u5x3 h.g41.c5343 b29 b132 b168 b61
  have b20 : ¬ v 20 := u4x1 h.g5.c434 (neg2 b19) (neg2 b43) (neg2 b44)
  exact u5x5 h.g39.c5020 b20 b127 b163 (neg2 b204) (neg2 b240)

theorem d9472 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 73 ∨ v 153 ∨ v 51 ∨ v 312 ∨ v 340 ∨ ¬ v 52 ∨ ¬ v 36 ∨ v 309 ∨ ¬ v 57 ∨ v 225 ∨ ¬ v 17 ∨ v 298 ∨ ¬ v 50 ∨ v 163 ∨ ¬ v 267 ∨ v 310 ∨ v 338 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b339 : v 339 := u17x5 (d9459 v h) b58 b73 b340 b312 b311 (neg2 b17) b298 (neg2 b50) b163 (neg2 b199) b310 b338 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b56 : v 56 := u16x1 (d9468 v h) b74 b153 b51 b340 (neg2 b52) (neg2 b36) b93 b225 (neg2 b57) b73 (neg2 b50) b338 b59 (neg2 b2) (neg2 b1)
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b15 : ¬ v 15 := u4x1 h.g1.c153 (neg2 b2) (neg2 b50) (neg2 b56)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  have b13 : v 13 := u4x1 (d7879 v h) b74 b5 b15
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17) (neg2 b23)

theorem d9473 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 153 ∨ v 225 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 19 ∨ ¬ v 267 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  exact u5x5 h.g41.c5480 b11 b38 b153 (neg2 b212) b225

theorem d9474 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 312 ∨ v 284 ∨ v 340 ∨ ¬ v 52 ∨ ¬ v 36 ∨ v 309 ∨ ¬ v 57 ∨ v 225 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 10 ∨ v 298 ∨ v 281 ∨ ¬ v 50 ∨ v 163 ∨ v 18 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b52)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b212 : ¬ v 212 := u8x0 (d9473 v h) b153 b225 (neg2 b17) (neg2 b35) (neg2 b19) (neg2 b267) (neg2 b1)
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b73 : v 73 := u22x1 (d9472 v h) b311 b153 b51 b312 b340 (neg2 b52) (neg2 b36) b309 (neg2 b57) b225 (neg2 b17) b298 (neg2 b50) b163 (neg2 b267) b310 b338 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 h.g22.c3096 (neg2 b73) b18
  have b283 : v 283 := u5x3 h.g47.c6627 (neg2 b73) b281 b282 b284
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b208 : v 208 := u2x1 h.g46.c6611 (neg2 b283)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b198 : ¬ v 198 := u15x7 (d8747 v h) (neg2 b107) b194 (neg2 b50) (neg2 b2) b94 (neg2 b158) b49 b300 (neg2 b1) b33 (neg2 b17) b59 (neg2 b35) b5
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b19) (neg2 b21)
  exact u6x6 (d8516 v h) (neg2 b70) b6 b198 b51 (neg2 b199) b5

theorem d9475 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 309 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : v 50 := u7x0 (d9465 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b19 : v 19 := u7x0 (d9467 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b17 : v 17 := u7x0 (d9471 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b27)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b225 : ¬ v 225 := u4x3 (d8027 v h) b168 b25 b49
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b240 : v 240 := u7x0 (d9461 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b20 : ¬ v 20 := u4x1 h.g4.c406 (neg2 b19) (neg2 b35) (neg2 b36)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b51 : ¬ v 51 := u4x2 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b52)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b153 : v 153 := u21x0 (d9474 v h) b312 b284 b340 (neg2 b52) (neg2 b36) b309 (neg2 b57) b225 (neg2 b17) (neg2 b19) (neg2 b10) b298 b281 (neg2 b50) b163 b18 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9476 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 36 ∨ v 58 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b204 : ¬ v 204 := u5x3 h.g38.c4912 b7 b36 b153 (neg2 b240)
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9477 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 122 ∨ ¬ v 17 ∨ ¬ v 19 ∨ v 168 ∨ ¬ v 172 ∨ ¬ v 240 ∨ ¬ v 262 ∨ ¬ v 199 ∨ v 7 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b25 : ¬ v 25 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b27)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b225 : ¬ v 225 := u4x3 (d8027 v h) b168 b25 b49
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b153 : v 153 := u9x0 (d9476 v h) b36 b58 b33 (neg2 b35) (neg2 b27) (neg2 b240) b7 (neg2 b158)
  have b373 : ¬ v 373 := u5x0 (d8608 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b345 : ¬ v 345 := u5x0 (d8610 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b317 : ¬ v 317 := u3x0 h.g49.c6894 (neg2 b153) b33
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b44 : v 44 := u5x2 h.g38.c4927 b7 b36 b189 (neg2 b240)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b204 : v 204 := u5x3 h.g41.c5343 b29 b132 b168 b61
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9478 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u7x0 (d9461 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u7x0 (d9465 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b19 : v 19 := u7x0 (d9467 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b17 : v 17 := u7x0 (d9471 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b27)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b36 : v 36 := u14x0 (d9477 v h) b122 (neg2 b17) (neg2 b19) b168 (neg2 b172) (neg2 b240) (neg2 b262) (neg2 b199) b7 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c406 (neg2 b19) (neg2 b35) (neg2 b36)
  have b309 : v 309 := u8x1 (d9475 v h) (neg2 b36) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  exact u5x5 h.g42.c5674 b30 b132 b168 b54 b62

theorem d9479 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 240 ∨ v 50 ∨ v 17 ∨ v 19 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b18 : v 18 := u5x0 h.g35.c4464 b127 (neg2 b158) b50 b58
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b136 : ¬ v 136 := u10x0 (d9434 v h) b327 b383 b355 (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b26 : v 26 := u5x0 h.g36.c4597 b34 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6508 (neg2 b172) b29
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9480 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 34 ∨ v 153 ∨ ¬ v 18 ∨ v 189 ∨ v 225 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9481 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 21 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 17 ∨ v 368 ∨ v 340 ∨ v 312 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b311 : ¬ v 311 := u3x0 h.g49.c6848 (neg2 b208) b21
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9482 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 50 ∨ v 17 ∨ v 19 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u10x0 (d9479 v h) b240 b50 b17 b19 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b204 : ¬ v 204 := u10x0 (d9408 v h) (neg2 b18) (neg2 b158) (neg2 b7) b240 (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b34 : v 34 := u5x1 h.g36.c4597 b26 (neg2 b158) b50 b240
  have b21 : ¬ v 21 := u7x0 (d9480 v h) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)
  have b208 : ¬ v 208 := u10x0 (d9481 v h) b21 b310 b366 b338 b17 b368 b340 b312 b5
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b29 : v 29 := u5x0 h.g41.c5368 (neg2 b136) b168 b204 b240
  exact u4x4 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25) (neg2 b29)

theorem d9483 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 50 ∨ v 17 ∨ v 19 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b18 : v 18 := u5x0 h.g35.c4464 b127 (neg2 b158) b50 b58
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b136 : ¬ v 136 := u10x0 (d9434 v h) b327 b383 b355 (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b35 : v 35 := u9x0 (d9258 v h) b345 b317 b373 (neg2 b235) (neg2 b199) (neg2 b158) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b35) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b51)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b132 : v 132 := u5x1 h.g41.c5367 b29 b45 b53 b61
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  exact u2x2 h.g22.c3102 (neg2 b102) b70

theorem d9484 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 17 ∨ v 19 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b240 : v 240 := u9x0 (d9482 v h) b50 b17 b19 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u9x0 (d9483 v h) b50 b17 b19 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b204 : ¬ v 204 := u9x1 (d9406 v h) b19 b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b34 : v 34 := u5x1 h.g36.c4590 b26 b168 b50 b58
  have b21 : ¬ v 21 := u7x0 (d9480 v h) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)
  have b208 : ¬ v 208 := u10x0 (d9481 v h) b21 b310 b366 b338 b17 b368 b340 b312 b5
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b29 : v 29 := u3x2 h.g45.c6500 (neg2 b269) (neg2 b136)
  exact u4x4 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25) (neg2 b29)

theorem d9485 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 52 ∨ v 17 ∨ v 19 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b20 : v 20 := u5x0 h.g39.c5024 b127 b163 b52 b60
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  exact u8x8 (d9385 v h) b17 b19 b310 b338 b366 (neg2 b235) (neg2 b199) b5

theorem d9486 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 163 ∨ ¬ v 235 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  exact u9x9 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353 b51

theorem d9487 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b50 : v 50 := u8x0 (d9484 v h) b17 b19 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b163 : v 163 := u10x0 (d9485 v h) b52 b17 b19 (neg2 b7) (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b204 : ¬ v 204 := u9x1 (d9406 v h) b19 b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b34 : ¬ v 34 := u4x0 h.g7.c652 (neg2 b35) (neg2 b50) (neg2 b51)
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  have b58 : v 58 := u5x4 h.g36.c4593 b26 b34 (neg2 b158) b204
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  exact u4x4 (d8013 v h) b41 b57 b17 b199

theorem d9488 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 73 ∨ v 163 ∨ v 20 ∨ v 18 ∨ v 340 ∨ v 312 ∨ v 19 ∨ ¬ v 7 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b74 : v 74 := u12x0 (d9463 v h) b73 b340 b19 (neg2 b58) b50 (neg2 b199) b338 b59 b195 b105 (neg2 b2)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b52 : v 52 := u5x3 h.g39.c5024 b20 b127 b163 b60
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b132 : ¬ v 132 := u3x1 h.g49.c6831 (neg2 b309) b20
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b54 : ¬ v 54 := u4x3 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5674 b30 b132 b168 b54 b62

theorem d9489 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b17 : v 17 := u7x0 (d9487 v h) b19 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b50 : v 50 := u13x0 (d9488 v h) b73 b163 b20 b18 b340 b312 b19 (neg2 b7) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b58 : v 58 := u17x0 (d9459 v h) b73 b340 b312 b311 b339 (neg2 b17) b298 (neg2 b50) b163 (neg2 b199) b310 b338 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c5024 b20 b127 b163 b52
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d9490 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 50 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b18 : v 18 := u5x0 h.g35.c4464 b127 (neg2 b158) b50 b58
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b52 : v 52 := u5x3 h.g39.c5024 b20 b127 b163 b60
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b168 : ¬ v 168 := u10x8 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 b25
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d9491 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 168 ∨ v 34 ∨ v 50 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : v 26 := u5x0 h.g36.c4597 b34 (neg2 b158) b50 b240
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d9492 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 17 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b19 : v 19 := u6x0 (d9489 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u10x0 (d9490 v h) b50 b17 (neg2 b19) (neg2 b7) (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b240 : v 240 := u8x0 (d9491 v h) b168 b34 b50 (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : ¬ v 204 := u9x0 (d9415 v h) b58 (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u2x2 (d8058 v h) (neg2 b269) b25

theorem d9493 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 17 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u7x0 (d9492 v h) b17 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b19 : v 19 := u6x0 (d9489 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b20 : v 20 := u5x0 h.g39.c5024 b127 b163 b52 b60
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u7x0 (d9382 v h) (neg2 b19) (neg2 b7) (neg2 b20) (neg2 b235) (neg2 b199) (neg2 b1)
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b8 : v 8 := u5x0 h.g38.c4961 b122 b44 b52 b60
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9494 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u6x0 (d9489 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b50 : v 50 := u7x0 (d9492 v h) b17 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u7x0 (d9493 v h) b17 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d9495 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 356 ∨ v 328 ∨ v 384 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  have b212 : ¬ v 212 := u8x0 (d9473 v h) b153 b225 (neg2 b17) (neg2 b35) (neg2 b19) (neg2 b267) (neg2 b1)
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b132 : v 132 := u5x1 h.g37.c4776 b27 b168 (neg2 b199) (neg2 b235)
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b313 : ¬ v 313 := u3x0 h.g49.c6864 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b285 : ¬ v 285 := u3x0 h.g47.c6632 (neg2 b132) b28
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9496 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b7 : v 7 := u6x0 (d9478 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u6x0 (d9489 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b17 : v 17 := u6x0 (d9494 v h) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u12x0 (d9495 v h) b356 b328 b384 (neg2 b17) (neg2 b19) (neg2 b7) (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b60 : v 60 := u5x4 h.g39.c5024 b20 b127 b163 b52
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9497 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 7 ∨ ¬ v 18 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d9498 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 50 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u7x0 (d9497 v h) b7 (neg2 b18) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b204 : ¬ v 204 := u5x3 h.g38.c4911 b7 b36 b153 b225
  have b11 : ¬ v 11 := u8x0 (d9443 v h) b204 (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u9x1 (d9427 v h) b19 b11 b309 (neg2 b199) b324 (neg2 b163) b59 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g41.c5361 b29 b132 b45 b204 b61

theorem d9499 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 7 ∨ ¬ v 41 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b52 : v 52 := u5x3 h.g39.c5040 b20 b127 b44 b235
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b54 : ¬ v 54 := u4x3 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d9500 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b7 : v 7 := u7x0 (d9498 v h) b50 b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b52 : v 52 := u5x3 h.g39.c5040 b20 b127 b44 b235
  have b11 : ¬ v 11 := u7x0 (d9499 v h) (neg2 b7) (neg2 b41) (neg2 b18) b235 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u9x1 (d9427 v h) b19 b11 b309 (neg2 b199) b324 (neg2 b163) b59 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d9501 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 262 ∨ v 153 ∨ v 240 ∨ v 17 ∨ v 7 ∨ ¬ v 50 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b13 : ¬ v 13 := u8x0 (d9460 v h) (neg2 b25) b168 (neg2 b50) b240 b132 (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g5.c413 (neg2 b20) (neg2 b36) (neg2 b39)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b66 : ¬ v 66 := u4x1 (d8473 v h) b13 b23 b5
  have b68 : ¬ v 68 := u5x0 (d8456 v h) b13 b180 b23 b5
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b111 : ¬ v 111 := u3x0 h.g22.c3177 (neg2 b67) b7
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d9502 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 41 ∨ v 240 ∨ v 7 ∨ ¬ v 50 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b13 : ¬ v 13 := u8x0 (d9460 v h) (neg2 b25) b168 (neg2 b50) b240 b132 (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b15 : v 15 := u4x2 (d7906 v h) b78 b7 b13
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

theorem d9503 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 7 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : v 50 := u6x0 (d9500 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b240 : ¬ v 240 := u7x0 (d9497 v h) b7 (neg2 b18) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b267 : ¬ v 267 := u14x0 (d9501 v h) b225 (neg2 b6) (neg2 b35) (neg2 b27) (neg2 b262) b153 b240 b17 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : v 168 := u10x0 (d9502 v h) (neg2 b6) (neg2 b27) (neg2 b41) b240 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  exact u5x5 h.g38.c4923 b7 b36 (neg2 b168) b52 b225

theorem d9504 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 311 ∨ v 367 ∨ v 339 ∨ ¬ v 267 ∨ ¬ v 199 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 7 ∨ ¬ v 50 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b240 : v 240 := u14x7 (d9501 v h) (neg2 b267) b225 (neg2 b6) (neg2 b35) (neg2 b27) (neg2 b262) b153 b17 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : v 29 := u5x0 h.g41.c5376 (neg2 b136) b168 b53 b61
  have b10 : v 10 := u5x0 h.g40.c5232 (neg2 b136) b45 b53 b61
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d9506 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 163 ∨ ¬ v 17 ∨ ¬ v 50 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d9507 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 163 ∨ ¬ v 17 ∨ ¬ v 50 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d9508 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 17 ∨ ¬ v 50 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b15 : ¬ v 15 := u7x0 (d9506 v h) b163 (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u7x0 (d9507 v h) b163 (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)
  have b11 : v 11 := u4x0 (d7897 v h) b13 b5 b15
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d9510 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 36 ∨ ¬ v 168 ∨ v 240 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 7 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b225 : v 225 := u5x4 h.g38.c4920 b7 b36 (neg2 b168) (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d9511 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : ¬ v 18 := u7x0 (d9503 v h) b7 b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u6x0 (d9500 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b17 : v 17 := u15x0 (d9504 v h) b311 b367 b339 (neg2 b267) (neg2 b199) b310 b338 b366 b7 (neg2 b50) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9508 v h) (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b25 : ¬ v 25 := u10x0 (d9510 v h) b36 (neg2 b168) b240 (neg2 b27) (neg2 b35) b7 (neg2 b158) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b204 : ¬ v 204 := u7x0 (d9308 v h) b25 b36 b28 b153 b7 (neg2 b168)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b11 : ¬ v 11 := u8x0 (d9443 v h) b204 (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b276 : ¬ v 276 := u9x1 (d9427 v h) b19 b11 b309 (neg2 b199) b324 (neg2 b163) b59 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u5x5 h.g41.c5392 b29 (neg2 b136) b45 b53 b240

theorem d9512 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 7 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : ¬ v 18 := u7x0 (d9503 v h) b7 b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u6x0 (d9500 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b17 : v 17 := u15x0 (d9504 v h) b311 b367 b339 (neg2 b267) (neg2 b199) b310 b338 b366 b7 (neg2 b50) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9508 v h) (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b168 : ¬ v 168 := u8x0 (d9511 v h) b240 b7 b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b41 : ¬ v 41 := u10x3 (d9502 v h) b168 (neg2 b6) (neg2 b27) b240 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u8x0 (d9460 v h) (neg2 b25) b168 (neg2 b50) b240 b132 (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d9513 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u6x0 (d9500 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b18 : ¬ v 18 := u7x0 (d9503 v h) b7 b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b17 : v 17 := u15x0 (d9504 v h) b311 b367 b339 (neg2 b267) (neg2 b199) b310 b338 b366 b7 (neg2 b50) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9508 v h) (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b240 : v 240 := u7x0 (d9512 v h) b7 b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d9514 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 52 ∨ ¬ v 7 ∨ v 235 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d9515 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 35 ∨ v 42 ∨ v 225 ∨ v 189 ∨ ¬ v 163 ∨ v 153 ∨ v 18 ∨ ¬ v 7 ∨ v 19 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9517 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u6x0 (d9513 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u6x0 (d9500 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b18 : ¬ v 18 := u7x0 (d9514 v h) b52 (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9518 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 60 ∨ ¬ v 267 ∨ ¬ v 199 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 52 ∨ ¬ v 7 ∨ v 19 ∨ v 235 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u7x0 (d9514 v h) b52 (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : ¬ v 8 := u13x0 (d9515 v h) (neg2 b6) (neg2 b35) b42 b225 b189 (neg2 b163) b153 b18 (neg2 b7) b19 b5 (neg2 b1)
  have b122 : v 122 := u5x1 h.g38.c4961 b8 b44 b52 b60
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b93 : v 93 := u7x5 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b59
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  exact u3x3 h.g48.c6738 (neg2 b298) (neg2 b122) b58

theorem d9519 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 163 ∨ v 60 ∨ ¬ v 199 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b382 : ¬ v 382 := u3x0 h.g56.c7436 (neg2 b132) b60
  have b354 : ¬ v 354 := u3x0 h.g53.c7204 (neg2 b132) b60
  have b326 : ¬ v 326 := u3x0 h.g50.c6972 (neg2 b132) b60
  have b298 : ¬ v 298 := u3x0 h.g48.c6740 (neg2 b132) b60
  have b93 : v 93 := u7x5 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b59
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d9520 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b50 : v 50 := u6x0 (d9500 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u6x0 (d9513 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b18 : ¬ v 18 := u7x0 (d9514 v h) b52 (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u6x0 (d9517 v h) b19 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b17 : v 17 := u14x0 (d9518 v h) b60 (neg2 b267) (neg2 b199) b310 b338 b366 b52 (neg2 b7) b19 b235 b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b163 : v 163 := u6x0 (d9508 v h) (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u5x2 h.g39.c5031 b20 b127 b52 b235
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b132 : ¬ v 132 := u5x0 (d9519 v h) (neg2 b163) b60 (neg2 b199) b59
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b26 : ¬ v 26 := u4x0 h.g6.c568 (neg2 b27) (neg2 b50) (neg2 b51)
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b230 : ¬ v 230 := u5x4 h.g35.c4529 b26 b132 b168 b204
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d9521 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 50 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b19 : v 19 := u5x0 (d9520 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u7x0 (d9497 v h) b7 (neg2 b18) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d9522 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 42 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 18 ∨ v 50 ∨ ¬ v 19 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b26 : v 26 := u5x0 h.g36.c4606 b34 b42 b50 b240
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b270 : v 270 := u8x5 (d9428 v h) (neg2 b26) b272 (neg2 b19) (neg2 b199) (neg2 b18) (neg2 b2) (neg2 b1)
  exact u3x3 h.g45.c6507 (neg2 b270) (neg2 b163) b27

theorem d9523 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 312 ∨ v 11 ∨ ¬ v 6 ∨ v 274 ∨ ¬ v 262 ∨ v 275 ∨ v 153 ∨ v 17 ∨ v 225 ∨ ¬ v 18 ∨ ¬ v 19 ∨ v 209 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b22 : ¬ v 22 := u4x1 h.g4.c408 (neg2 b19) (neg2 b35) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c268 (neg2 b6) (neg2 b35) (neg2 b38)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u5x5 h.g12.c1349 b17 b21 b22 (neg2 b75) b68

theorem d9524 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b19 : v 19 := u5x0 (d9520 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b7 : v 7 := u6x0 (d9521 v h) b50 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b11 : ¬ v 11 := u7x0 (d9499 v h) (neg2 b7) (neg2 b41) (neg2 b18) b235 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b240 : v 240 := u9x0 (d9522 v h) b42 (neg2 b163) (neg2 b199) (neg2 b18) b50 (neg2 b19) (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b267 : ¬ v 267 := u15x0 (d9523 v h) b312 b11 (neg2 b6) b274 (neg2 b262) b275 b153 b17 b225 (neg2 b18) (neg2 b19) b209 b5 (neg2 b2)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b26 : ¬ v 26 := u8x0 (d9428 v h) b272 (neg2 b19) (neg2 b199) (neg2 b18) b270 (neg2 b2) (neg2 b1)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b58 : v 58 := u5x4 h.g36.c4593 b26 b34 (neg2 b158) b204
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  exact u5x5 (d9519 v h) (neg2 b132) (neg2 b163) b60 (neg2 b199) b59

theorem d9525 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 18 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b50 : v 50 := u5x0 (d9524 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u5x0 (d9520 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u7x0 (d9497 v h) b7 (neg2 b18) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b168 : v 168 := u10x0 (d9502 v h) (neg2 b6) (neg2 b27) (neg2 b41) b240 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  exact u5x5 h.g39.c5028 b20 b127 (neg2 b168) (neg2 b204) b235

theorem d9526 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u5x0 (d9524 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u6x0 (d9525 v h) (neg2 b18) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u7x7 (d9514 v h) (neg2 b18) b52 (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)

theorem d9527 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 50 ∨ v 235 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : v 17 := u5x0 h.g33.c4209 b127 b163 b49 b235
  exact u6x6 (d9508 v h) b163 (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)

theorem d9528 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 153 ∨ ¬ v 41 ∨ v 17 ∨ ¬ v 27 ∨ v 7 ∨ ¬ v 163 ∨ ¬ v 262 ∨ ¬ v 267 ∨ ¬ v 50 ∨ ¬ v 35 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b168 : v 168 := u10x0 (d9502 v h) (neg2 b6) (neg2 b27) (neg2 b41) b240 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b225 : v 225 := u14x1 (d9501 v h) (neg2 b267) (neg2 b6) (neg2 b35) (neg2 b27) (neg2 b262) b153 b240 b17 b7 (neg2 b50) b49 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  exact u4x4 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d9529 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 7 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : ¬ v 18 := u5x0 (d9526 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u5x0 (d9524 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9527 v h) (neg2 b50) b235 b49 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b19 : v 19 := u5x0 (d9520 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b240 : v 240 := u14x0 (d9528 v h) b153 (neg2 b41) b17 (neg2 b27) b7 (neg2 b163) (neg2 b262) (neg2 b267) (neg2 b50) (neg2 b35) b49 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : v 29 := u5x0 h.g41.c5376 (neg2 b136) b168 b53 b61
  have b10 : v 10 := u5x0 h.g40.c5232 (neg2 b136) b45 b53 b61
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d9530 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : ¬ v 18 := u5x0 (d9526 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u5x0 (d9524 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9527 v h) (neg2 b50) b235 b49 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : v 19 := u5x0 (d9520 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b198 : ¬ v 198 := u8x0 (d8754 v h) b235 (neg2 b199) (neg2 b1) (neg2 b17) b59 b5 (neg2 b19)
  exact u9x9 (d8765 v h) (neg2 b6) (neg2 b2) b198 b235 (neg2 b199) (neg2 b1) (neg2 b17) b5 (neg2 b19)

theorem d9531 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u5x0 (d9496 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u5x0 (d9520 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u5x0 (d9524 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u5x0 (d9526 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b262 : v 262 := u5x1 (d9335 v h) (neg2 b199) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9527 v h) (neg2 b50) b235 b49 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b17 : ¬ v 17 := u5x0 (d9530 v h) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b7 : v 7 := u6x1 (d9529 v h) b17 (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5040 b127 b44 b52 b235
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b60 : v 60 := u5x4 h.g39.c5015 b8 b36 b44 b52
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9532 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 240 ∨ v 365 ∨ v 366 ∨ v 368 ∨ ¬ v 275 ∨ v 7 ∨ v 50 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b26 : ¬ v 26 := u10x4 (d9444 v h) (neg2 b275) b368 b366 (neg2 b41) b240 b365 b7 (neg2 b2) (neg2 b1)
  exact u5x5 h.g36.c4579 b26 (neg2 b122) b42 b50 b240

theorem d9533 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 9 ∨ ¬ v 21 ∨ v 189 ∨ v 153 ∨ ¬ v 20 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d9534 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 19 ∨ ¬ v 235 ∨ v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b225 : v 225 := u7x0 (d9533 v h) b9 (neg2 b21) b189 b153 (neg2 b20) b7
  have b41 : v 41 := u4x2 (d8018 v h) (neg2 b225) b17 b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b240 : v 240 := u11x1 (d9532 v h) (neg2 b41) b365 b366 b368 (neg2 b275) b7 b50 (neg2 b122) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  exact u14x14 (d9357 v h) (neg2 b235) b17 b7 (neg2 b52) (neg2 b240) (neg2 b20) (neg2 b163) b379 b295 b351 (neg2 b168) b50 b59 b5

theorem d9535 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 21 ∨ v 189 ∨ v 17 ∨ v 18 ∨ v 366 ∨ v 368 ∨ v 276 ∨ v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u11x0 (d9532 v h) b240 b365 b366 b368 (neg2 b275) b7 b50 (neg2 b122) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b25 : v 25 := u5x0 h.g34.c4302 b132 b41 b204 b240
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b42 : v 42 := u5x2 h.g35.c4500 b18 (neg2 b122) b50 b58
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  exact u4x4 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42) (neg2 b45)

theorem d9536 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 235 ∨ v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u8x0 (d9534 v h) b19 (neg2 b235) b7 b50 b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b240 : v 240 := u13x0 (d9535 v h) (neg2 b21) b189 b17 b18 b366 b368 b276 b7 b50 b59 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  exact u14x14 (d9357 v h) (neg2 b235) b17 b7 (neg2 b52) (neg2 b240) (neg2 b20) (neg2 b163) b379 b295 b351 (neg2 b168) b50 b59 b5

theorem d9537 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 368 ∨ v 340 ∨ v 312 ∨ ¬ v 208 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b311 : ¬ v 311 := u3x0 h.g49.c6848 (neg2 b208) b21
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9538 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 335 ∨ v 363 ∨ v 307 ∨ ¬ v 21 ∨ v 362 ∨ v 334 ∨ v 306 ∨ ¬ v 17 ∨ ¬ v 27 ∨ ¬ v 235 ∨ ¬ v 261 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inl z))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g14.c1653 b26 b29 b70 b71 b72

theorem d9539 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 25 ∨ v 365 ∨ v 366 ∨ v 368 ∨ ¬ v 275 ∨ v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u11x0 (d9532 v h) b240 b365 b366 b368 (neg2 b275) b7 b50 (neg2 b122) (neg2 b2) (neg2 b1)
  exact u4x4 (d8044 v h) b240 b25 b49 b41

theorem d9540 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 235 ∨ v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b18 : ¬ v 18 := u8x0 (d9534 v h) b19 (neg2 b235) b7 b50 b59 (neg2 b2) (neg2 b1)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b17 : v 17 := u8x0 (d9536 v h) b19 (neg2 b235) b7 b50 b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b334 : ¬ v 334 := u3x0 h.g51.c7038 (neg2 b168) b8
  have b362 : ¬ v 362 := u3x0 h.g54.c7270 (neg2 b168) b8
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  have b25 : ¬ v 25 := u14x0 (d9538 v h) b335 b363 b307 (neg2 b21) b362 b334 b306 (neg2 b17) (neg2 b27) (neg2 b235) (neg2 b261) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u11x0 (d9539 v h) b25 b365 b366 b368 (neg2 b275) b7 b50 b59 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b53 : ¬ v 53 := u4x3 h.g5.c467 (neg2 b20) (neg2 b21) (neg2 b52)
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g19.c2547 b50 b53 b70 b71 b72

theorem d9541 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b19 : v 19 := u7x0 (d9540 v h) (neg2 b235) b7 b50 b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : v 225 := u5x4 h.g38.c4923 b7 b36 (neg2 b168) b52
  exact u5x5 (d8326 v h) b49 b352 b380 (neg2 b225) b324

theorem d9547 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 225 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr z))
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  exact u5x5 (d8326 v h) b49 b352 b380 (neg2 b225) b324

theorem d9552 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 51 ∨ v 325 ∨ ¬ v 244 ∨ ¬ v 163 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  exact u9x9 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353 b51

theorem d9556 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 368 ∨ v 340 ∨ v 312 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 18 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b311 : ¬ v 311 := u3x0 h.g49.c6845 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9564 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 42 ∨ v 235 ∨ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d9565 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u6x0 (d9541 v h) b7 b50 b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u5x1 (d9336 v h) b235 b199 (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b11 : ¬ v 11 := u7x0 (d9343 v h) (neg2 b17) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u6x0 (d9564 v h) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9566 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : ¬ v 18 := u5x1 (d9336 v h) b235 b199 (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17) (neg2 b20)

theorem d9567 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 365 ∨ v 309 ∨ v 337 ∨ ¬ v 235 ∨ v 269 ∨ ¬ v 7 ∨ v 50 ∨ v 361 ∨ v 333 ∨ v 305 ∨ v 277 ∨ ¬ v 266 ∨ v 272 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  exact u5x5 h.g19.c2493 b50 b69 b70 b71 b72

theorem d9568 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 194 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 208 ∨ ¬ v 7 ∨ v 199 ∨ v 158 ∨ v 49 ∨ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b36 : v 36 := u5x1 h.g39.c4991 b8 b158 b194 b60
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d9569 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 18 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u5x0 (d9565 v h) b50 b59 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b17 : ¬ v 17 := u17x0 (d9567 v h) b365 b309 b337 (neg2 b235) b269 (neg2 b7) b50 b361 b333 b305 b277 (neg2 b266) b272 (neg2 b3) b5 (neg2 b1)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b41 : v 41 := u12x0 (d9568 v h) b194 (neg2 b21) (neg2 b20) b17 (neg2 b208) (neg2 b7) b199 b158 b49 b127 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b230 : ¬ v 230 := u5x4 h.g35.c4472 b18 b127 b42 b50
  have b36 : v 36 := u5x1 h.g39.c5007 b8 b44 b194 b230
  have b52 : ¬ v 52 := u4x3 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : v 225 := u5x4 h.g39.c5155 b9 b37 b153 (neg2 b208)
  exact u5x5 (d8326 v h) b49 b352 b380 (neg2 b225) b324

theorem d9570 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 20 ∨ v 18 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b7 : v 7 := u5x0 (d9565 v h) b50 b59 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b19 : v 19 := u8x0 (d9569 v h) (neg2 b168) (neg2 b20) b18 b50 b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b230 : ¬ v 230 := u8x0 (d9132 v h) b52 b89 b379 b323 b351 (neg2 b168) b50
  exact u5x5 h.g39.c5004 b8 b36 (neg2 b168) b52 b230

theorem d9571 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 204 ∨ ¬ v 20 ∨ v 17 ∨ v 18 ∨ ¬ v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b41 : v 41 := u12x0 (d9568 v h) b194 (neg2 b21) (neg2 b20) b17 (neg2 b208) (neg2 b7) b199 b158 b49 b127 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d9572 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 18 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b7 : v 7 := u5x0 (d9565 v h) b50 b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b17 : ¬ v 17 := u17x0 (d9567 v h) b365 b309 b337 (neg2 b235) b269 (neg2 b7) b50 b361 b333 b305 b277 (neg2 b266) b272 (neg2 b3) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b168 : ¬ v 168 := u7x0 (d9570 v h) (neg2 b20) b18 b50 b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b19 : v 19 := u9x0 (d9571 v h) (neg2 b204) (neg2 b20) b17 b18 (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b240 : ¬ v 240 := u5x4 h.g39.c4996 b8 b36 b158 b52
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d9573 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 204 ∨ ¬ v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d9574 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d9565 v h) b50 b59 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b17 : ¬ v 17 := u17x0 (d9567 v h) b365 b309 b337 (neg2 b235) b269 (neg2 b7) b50 b361 b333 b305 b277 (neg2 b266) b272 (neg2 b3) b5 (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d9572 v h) b18 b50 b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b57 : ¬ v 57 := u6x0 (d9573 v h) (neg2 b204) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 (d8903 v h) b18 b58 (neg2 b266) b199 b42

theorem d9575 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b7 : v 7 := u5x0 (d9565 v h) b50 b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u5x0 (d9574 v h) b50 b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b58 : v 58 := u9x1 (d9415 v h) (neg2 b204) (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u6x0 (d9573 v h) (neg2 b204) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d9576 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 18 ∨ v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b15 : ¬ v 15 := u6x0 (d9564 v h) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b11 : ¬ v 11 := u7x0 (d9343 v h) (neg2 b17) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9577 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 270 ∨ ¬ v 235 ∨ v 18 ∨ v 132 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7270 (neg2 b168) b8
  have b334 : ¬ v 334 := u3x0 h.g51.c7038 (neg2 b168) b8
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  have b25 : ¬ v 25 := u14x0 (d9538 v h) b335 b363 b307 (neg2 b21) b362 b334 b306 (neg2 b17) (neg2 b27) (neg2 b235) (neg2 b261) (neg2 b2) (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b225 : ¬ v 225 := u5x4 h.g34.c4309 b25 b132 b41 b49
  have b36 : v 36 := u5x1 h.g39.c4999 b8 (neg2 b168) b194 (neg2 b240)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d9578 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 ∨ ¬ v 270 ∨ ¬ v 235 ∨ v 18 ∨ v 132 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b19 : v 19 := u10x0 (d9577 v h) b41 (neg2 b17) (neg2 b270) (neg2 b235) b18 b132 b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b25 : ¬ v 25 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b27)
  have b240 : ¬ v 240 := u4x2 (d9115 v h) b52 (neg2 b168) b49
  exact u4x4 (d8044 v h) b240 b25 b49 b41

theorem d9579 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 18 ∨ v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b235 : v 235 := u6x0 (d9576 v h) b18 b7 b59 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b50 : v 50 := u4x0 (d9575 v h) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b26 : ¬ v 26 := u4x0 h.g6.c568 (neg2 b27) (neg2 b50) (neg2 b51)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u9x0 (d9578 v h) (neg2 b17) (neg2 b270) (neg2 b235) b18 b132 b59 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b57 : ¬ v 57 := u7x4 (d8133 v h) (neg2 b1) (neg2 b2) (neg2 b41) (neg2 b17) b199 b127
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b240 : v 240 := u5x4 h.g36.c4546 b26 b132 b42 b204
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b36 : v 36 := u5x1 h.g38.c4927 b7 b44 b189 (neg2 b240)
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9580 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 225 ∨ ¬ v 57 ∨ v 17 ∨ ¬ v 235 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 7 ∨ v 158 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  exact u5x5 h.g40.c5238 b10 b37 b158 (neg2 b208) b61

theorem d9581 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 17 ∨ ¬ v 235 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 7 ∨ v 199 ∨ v 158 ∨ v 49 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b19 : v 19 := u12x0 (d9580 v h) b225 (neg2 b57) b17 (neg2 b235) b365 b309 b337 b7 b158 b5 (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  exact u5x5 h.g38.c4923 b7 b36 (neg2 b168) b52 b225

theorem d9582 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : v 50 := u4x0 (d9575 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b235 : v 235 := u6x0 (d9576 v h) b18 b7 b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b26 : ¬ v 26 := u4x0 h.g6.c568 (neg2 b27) (neg2 b50) (neg2 b51)
  have b17 : ¬ v 17 := u6x0 (d9579 v h) b18 b7 b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b41 : v 41 := u12x0 (d9581 v h) b17 (neg2 b235) b365 b309 b337 b7 b199 b158 b49 b5 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b240 : v 240 := u5x4 h.g36.c4546 b26 b132 b42 b204
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  exact u5x5 h.g38.c4918 b7 b36 (neg2 b168) b189 (neg2 b240)

theorem d9583 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u4x0 (d9575 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u5x0 (d9582 v h) b7 b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b235 : v 235 := u5x0 (d9336 v h) (neg2 b18) b199 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b41 : v 41 := u12x0 (d9581 v h) b17 (neg2 b235) b365 b309 b337 b7 b199 b158 b49 b5 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b240 : ¬ v 240 := u7x1 (d9452 v h) (neg2 b168) (neg2 b50) b199 (neg2 b18) b49 b127
  have b26 : ¬ v 26 := u4x0 h.g6.c568 (neg2 b27) (neg2 b50) (neg2 b51)
  exact u5x5 h.g36.c4573 b26 (neg2 b122) b42 b204 b240

theorem d9584 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 18 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b7 : v 7 := u4x0 (d9583 v h) b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b57 : ¬ v 57 := u6x0 (d9573 v h) (neg2 b204) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 h.g20.c2818 b58 b69 b70 b71 b72

theorem d9585 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 35 ∨ v 17 ∨ v 18 ∨ ¬ v 235 ∨ v 52 ∨ ¬ v 7 ∨ v 199 ∨ v 158 ∨ v 49 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b36 : v 36 := u5x1 h.g39.c5006 b8 (neg2 b168) b52 b60
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  exact u12x12 (d9568 v h) b41 b194 (neg2 b21) (neg2 b20) b17 (neg2 b208) (neg2 b7) b199 b158 b49 b127 (neg2 b1)

theorem d9586 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 20 ∨ v 18 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u4x0 (d9575 v h) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b7 : v 7 := u4x0 (d9583 v h) b59 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b17 : ¬ v 17 := u5x0 (d9584 v h) b18 b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b34 : ¬ v 34 := u4x0 h.g7.c652 (neg2 b35) (neg2 b50) (neg2 b51)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b240 : ¬ v 240 := u4x2 (d9115 v h) b52 (neg2 b168) b49
  have b41 : v 41 := u14x0 (d9585 v h) (neg2 b168) (neg2 b20) (neg2 b35) b17 b18 (neg2 b235) b52 (neg2 b7) b199 b158 b49 b5 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b204 : ¬ v 204 := u4x2 (d9126 v h) b60 b57 (neg2 b168)
  have b27 : v 27 := u5x0 h.g37.c4783 b132 (neg2 b163) b204 b59
  have b26 : v 26 := u5x0 h.g36.c4600 b34 b42 b204 b240
  exact u4x4 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d9587 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 18 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u5x0 (d9584 v h) b18 b59 (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b7 : v 7 := u4x0 (d9583 v h) b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b50 : v 50 := u4x0 (d9575 v h) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b168 : ¬ v 168 := u6x0 (d9586 v h) (neg2 b20) b18 b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b19 : v 19 := u9x0 (d9571 v h) (neg2 b204) (neg2 b20) b17 b18 (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u6x0 (d9573 v h) (neg2 b204) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b230 : v 230 := u5x4 h.g39.c4995 b8 b36 b158 b52
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  exact u5x5 h.g35.c4466 b18 b127 b42 b199 (neg2 b230)

theorem d9588 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b7 : v 7 := u4x0 (d9583 v h) b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u5x0 (d9584 v h) b18 b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u5x0 (d9587 v h) b18 b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b57 : ¬ v 57 := u6x0 (d9573 v h) (neg2 b204) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 (d8903 v h) b18 b58 (neg2 b266) b199 b42

theorem d9589 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u4x0 (d9531 v h) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b50 : v 50 := u4x0 (d9575 v h) b59 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u4x0 (d9583 v h) b59 (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b235 : v 235 := u5x0 (d9566 v h) (neg2 b7) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b18 : v 18 := u4x0 (d9588 v h) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g5.c456 (neg2 b18) (neg2 b50) (neg2 b51)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b204 : ¬ v 204 := u9x1 (d9406 v h) b19 b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9590 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b15 : ¬ v 15 := u6x0 (d9564 v h) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9343 v h) (neg2 b17) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9591 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 279 ∨ v 311 ∨ v 310 ∨ v 278 ∨ v 277 ∨ ¬ v 276 ∨ v 309 ∨ ¬ v 3 ∨ v 105 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b12 : v 12 := u3x2 h.g46.c6591 (neg2 b280) (neg2 b248)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d9592 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ v 278 ∨ v 362 ∨ v 306 ∨ v 361 ∨ v 305 ∨ v 277 ∨ ¬ v 276 ∨ v 309 ∨ ¬ v 3 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 17 ∨ v 18 ∨ v 105 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b102 : v 102 := u11x0 (d9591 v h) b279 b311 b310 b278 b277 (neg2 b276) b309 (neg2 b3) b105 (neg2 b1)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b72 : v 72 := u12x3 (d8752 v h) (neg2 b70) (neg2 b276) b305 b307 b306 b18 b6 (neg2 b3) (neg2 b1) (neg2 b17) b105
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b12 : v 12 := u3x2 h.g54.c7288 (neg2 b364) (neg2 b248)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d9593 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 163 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b362 : ¬ v 362 := u3x0 h.g54.c7270 (neg2 b168) b8
  have b278 : ¬ v 278 := u3x0 h.g46.c6574 (neg2 b168) b8
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b25 : ¬ v 25 := u17x0 (d9592 v h) (neg2 b27) b278 b362 b306 b361 b305 b277 (neg2 b276) b309 (neg2 b3) (neg2 b163) (neg2 b199) (neg2 b17) b18 b105 (neg2 b1)
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b296 : ¬ v 296 := u3x0 h.g48.c6723 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b22 : ¬ v 22 := u7x0 (d9354 v h) b230 (neg2 b17) b158 (neg2 b20) (neg2 b3) (neg2 b49)
  have b36 : v 36 := u5x1 h.g39.c5001 b8 (neg2 b168) (neg2 b204) b230
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b102 : v 102 := u11x0 (d9591 v h) b279 b311 b310 b278 b277 (neg2 b276) b309 (neg2 b3) b105 (neg2 b1)
  have b15 : v 15 := u9x3 (d8377 v h) b18 (neg2 b102) b50 (neg2 b1) (neg2 b17) (neg2 b49) b235 b5
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g44.c6259 b24 b127 b48 b56 b235

theorem d9594 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 309 ∨ v 49 ∨ ¬ v 163 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 199 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b362 : ¬ v 362 := u3x0 h.g54.c7270 (neg2 b168) b8
  have b278 : ¬ v 278 := u3x0 h.g46.c6574 (neg2 b168) b8
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  exact u17x17 (d9592 v h) (neg2 b25) (neg2 b27) b278 b362 b306 b361 b305 b277 (neg2 b276) b309 (neg2 b3) (neg2 b163) (neg2 b199) (neg2 b17) b18 b105 (neg2 b1)

theorem d9595 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 163 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : v 50 := u11x0 (d9593 v h) (neg2 b163) b41 (neg2 b168) (neg2 b20) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b225 : ¬ v 225 := u4x0 (d7991 v h) b3 b49 b41
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b204 : ¬ v 204 := u5x3 h.g38.c4920 b7 b36 (neg2 b168) b225
  have b189 : v 189 := u5x3 h.g38.c4910 b7 b36 b153 b60
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x1 h.g6.c569 (neg2 b26) (neg2 b50) (neg2 b52)
  have b34 : v 34 := u9x5 (d9223 v h) (neg2 b230) b374 b346 b290 b318 (neg2 b158) (neg2 b2) (neg2 b1)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b27 : v 27 := u9x6 (d9210 v h) (neg2 b199) b28 (neg2 b168) b369 b341 b313 (neg2 b240) b7
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d9596 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u11x0 (d9593 v h) (neg2 b163) b41 (neg2 b168) (neg2 b20) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b262 : ¬ v 262 := u11x0 (d9595 v h) (neg2 b163) b41 (neg2 b168) (neg2 b20) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b309 : v 309 := u13x1 (d9594 v h) (neg2 b261) b49 (neg2 b163) b41 (neg2 b168) (neg2 b20) (neg2 b199) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  exact u3x3 h.g49.c6829 (neg2 b309) (neg2 b122) b18

theorem d9597 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u6x6 (d9508 v h) b163 (neg2 b17) (neg2 b50) b235 (neg2 b2) (neg2 b1)

theorem d9598 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 19 ∨ v 25 ∨ v 240 ∨ v 306 ∨ v 305 ∨ ¬ v 276 ∨ ¬ v 3 ∨ v 309 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 50 ∨ ¬ v 41 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b26 : v 26 := u5x0 h.g36.c4546 b132 b42 b204 b240
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b11 : ¬ v 11 := u8x0 (d9443 v h) b204 (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b301 : ¬ v 301 := u2x0 h.g48.c6761 b140
  have b304 : ¬ v 304 := u2x0 h.g48.c6785 b248
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b6 : v 6 := u10x9 (d9141 v h) (neg2 b199) b310 b19 b105 b309 b312 b308 b306 b305
  have b53 : v 53 := u9x0 (d9552 v h) b51 b325 (neg2 b244) (neg2 b163) b379 b351 b323 b89
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b29 : ¬ v 29 := u4x1 h.g6.c570 (neg2 b26) (neg2 b50) (neg2 b53)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b68 : ¬ v 68 := u6x0 (d8405 v h) (neg2 b199) b43 b51 (neg2 b163) b5
  have b67 : v 67 := u5x3 h.g13.c1572 b25 b29 b66 b68
  exact u3x3 h.g22.c3144 (neg2 b107) (neg2 b67) b5

theorem d9601 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 50 ∨ ¬ v 41 ∨ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g43.c5934 b23 b127 b47 b55 b235

theorem d9602 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 50 ∨ ¬ v 41 ∨ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6259 b24 b127 b48 b56 b235

theorem d9603 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b13 : ¬ v 13 := u7x0 (d9601 v h) (neg2 b50) (neg2 b41) b235 (neg2 b17) (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u7x0 (d9602 v h) (neg2 b50) (neg2 b41) b235 (neg2 b17) (neg2 b2) (neg2 b1)
  have b11 : v 11 := u4x0 (d7924 v h) b13 b7 b15
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d9604 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 168 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b276 : v 276 := u5x2 (d9413 v h) b262 b7 b274 b270
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b11 : v 11 := u9x1 (d9432 v h) b7 (neg2 b42) b262 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d9605 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 122 ∨ v 168 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b50 : v 50 := u8x0 (d9604 v h) b168 b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b262 : ¬ v 262 := u2x1 h.g56.c7502 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b276 : v 276 := u5x2 (d9413 v h) b262 b7 b274 b270
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  exact u17x17 (d9592 v h) (neg2 b25) (neg2 b27) b278 b362 b306 b361 b305 b277 (neg2 b276) b309 (neg2 b3) (neg2 b163) (neg2 b199) (neg2 b17) b18 b105 (neg2 b1)

theorem d9606 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 6 ∨ v 49 ∨ v 168 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 132 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d9607 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 287 ∨ v 286 ∨ ¬ v 240 ∨ ¬ v 6 ∨ ¬ v 158 ∨ ¬ v 122 ∨ v 49 ∨ v 168 ∨ ¬ v 20 ∨ ¬ v 199 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  exact u14x14 (d9091 v h) (neg2 b122) b316 b288 b372 b344 b287 b371 b343 b315 b370 b314 b286 b342 b26

theorem d9608 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 20 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u7x0 (d9603 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u10x2 (d9596 v h) (neg2 b163) b41 (neg2 b20) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u8x0 (d9604 v h) b168 b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u9x0 (d9605 v h) (neg2 b122) b168 b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b240 : v 240 := u9x0 (d9606 v h) (neg2 b6) b49 b168 b41 (neg2 b163) (neg2 b199) b132 (neg2 b59)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b172 : ¬ v 172 := u5x2 h.g40.c5275 b21 b127 b53 b235
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b3 : ¬ v 3 := u14x0 (d9607 v h) b287 b286 (neg2 b240) (neg2 b6) (neg2 b158) (neg2 b122) b49 b168 (neg2 b20) (neg2 b199) (neg2 b17) (neg2 b2) (neg2 b1)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b29 : v 29 := u5x0 h.g41.c5349 b132 b168 b53 b61
  have b204 : ¬ v 204 := u10x9 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  exact u5x5 h.g36.c4565 b26 (neg2 b122) (neg2 b158) b204 (neg2 b230)

theorem d9609 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 53 ∨ v 313 ∨ ¬ v 136 ∨ ¬ v 240 ∨ ¬ v 158 ∨ v 168 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7097 (neg2 b136) b29
  have b369 : ¬ v 369 := u3x0 h.g54.c7329 (neg2 b136) b29
  have b61 : v 61 := u5x4 h.g41.c5376 b29 (neg2 b136) b168 b53
  have b204 : ¬ v 204 := u10x1 (d9095 v h) b28 b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  exact u5x5 h.g36.c4539 b26 b132 (neg2 b158) b204 b58

theorem d9610 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u7x0 (d9603 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u10x2 (d9596 v h) (neg2 b163) b41 (neg2 b20) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u8x0 (d9604 v h) b168 b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b122 : ¬ v 122 := u8x0 (d9608 v h) (neg2 b20) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b240 : v 240 := u9x0 (d9606 v h) (neg2 b6) b49 b168 b41 (neg2 b163) (neg2 b199) b132 (neg2 b59)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b25 : ¬ v 25 := u12x0 (d9609 v h) b53 b313 (neg2 b136) (neg2 b240) (neg2 b158) b168 (neg2 b20) (neg2 b17) b7 (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b312 : ¬ v 312 := u3x0 h.g49.c6853 (neg2 b230) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9611 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u7x0 (d9610 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u7x0 (d9603 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b52 : v 52 := u5x3 h.g39.c5031 b20 b127 (neg2 b168) b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b49 : ¬ v 49 := u7x4 (d8540 v h) (neg2 b1) (neg2 b2) (neg2 b17) b235 (neg2 b158) b127
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g3.c317 (neg2 b8) (neg2 b50) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b189 : v 189 := u5x3 h.g38.c4919 b7 b36 (neg2 b168) b60
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9612 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b168 : ¬ v 168 := u7x0 (d9611 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u9x9 (d9605 v h) (neg2 b261) (neg2 b122) b168 b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)

theorem d9613 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 53 ∨ ¬ v 9 ∨ v 204 ∨ v 168 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b58 : v 58 := u5x4 h.g35.c4530 b26 b132 b168 b204
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5349 b29 b132 b168 b53 b61

theorem d9614 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : v 199 := u7x0 (d9590 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b41 : ¬ v 41 := u7x0 (d9603 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u7x0 (d9610 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u7x0 (d9611 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u8x0 (d9604 v h) b168 b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b261 : ¬ v 261 := u7x0 (d9612 v h) b235 (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b240 : v 240 := u9x0 (d9606 v h) (neg2 b6) b49 b168 b41 (neg2 b163) (neg2 b199) b132 (neg2 b59)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b25 : ¬ v 25 := u8x0 (d9613 v h) b53 (neg2 b9) b204 b168 b132 (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b29 : v 29 := u5x0 h.g41.c5349 b132 b168 b53 b61
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d9615 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 208 ∨ v 362 ∨ v 334 ∨ v 306 ∨ v 365 ∨ v 309 ∨ v 337 ∨ ¬ v 27 ∨ ¬ v 261 ∨ ¬ v 163 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  exact u14x14 (d9538 v h) (neg2 b25) b335 b363 b307 (neg2 b21) b362 b334 b306 (neg2 b17) (neg2 b27) (neg2 b235) (neg2 b261) (neg2 b2) (neg2 b1)

theorem d9616 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 25 ∨ ¬ v 51 ∨ v 8 ∨ v 158 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 168 ∨ ¬ v 235 ∨ ¬ v 17 ∨ v 18 ∨ v 132 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  have b35 : v 35 := u5x1 h.g37.c4755 b6 (neg2 b163) b194 (neg2 b235)
  have b36 : v 36 := u5x1 h.g38.c4990 b8 b158 b194 (neg2 b240)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9617 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 50 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b334 : ¬ v 334 := u3x0 h.g51.c7038 (neg2 b168) b8
  have b362 : ¬ v 362 := u3x0 h.g54.c7270 (neg2 b168) b8
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b25 : ¬ v 25 := u15x0 (d9615 v h) (neg2 b208) b362 b334 b306 b365 b309 b337 (neg2 b27) (neg2 b261) (neg2 b163) (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u14x0 (d9616 v h) b25 (neg2 b51) b8 b158 b41 (neg2 b163) (neg2 b168) (neg2 b235) (neg2 b17) b18 b132 (neg2 b59) b5
  have b57 : v 57 := u5x4 h.g34.c4304 b25 b132 b41 b204
  exact u4x4 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b57) (neg2 b59)

theorem d9618 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : v 158 := u11x0 (d9617 v h) b50 b41 (neg2 b163) (neg2 b20) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d9619 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 49 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u3x0 h.g45.c6441 (neg2 b168) b8
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b334 : ¬ v 334 := u3x0 h.g51.c7038 (neg2 b168) b8
  have b362 : ¬ v 362 := u3x0 h.g54.c7270 (neg2 b168) b8
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b25 : v 25 := u14x1 (d9616 v h) b49 (neg2 b51) b8 b158 b41 (neg2 b163) (neg2 b168) (neg2 b235) (neg2 b17) b18 b132 (neg2 b59) b5
  exact u15x15 (d9615 v h) (neg2 b25) (neg2 b208) b362 b334 b306 b365 b309 b337 (neg2 b27) (neg2 b261) (neg2 b163) (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)

theorem d9620 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 163 ∨ ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b50 : v 50 := u10x0 (d9618 v h) b41 (neg2 b163) (neg2 b20) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b8 : v 8 := u10x0 (d9619 v h) b49 b41 (neg2 b163) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b225 : ¬ v 225 := u4x0 (d7991 v h) b3 b49 b41
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u5x3 h.g35.c4458 b18 b127 (neg2 b158) b58
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b35 : v 35 := u5x1 h.g36.c4668 b5 b153 (neg2 b199) (neg2 b235)
  have b36 : v 36 := u5x1 h.g38.c4923 b7 (neg2 b168) b52 b225
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9621 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 49 ∨ v 57 ∨ v 44 ∨ ¬ v 163 ∨ ¬ v 168 ∨ ¬ v 235 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b60 : ¬ v 60 := u4x3 h.g9.c770 (neg2 b51) (neg2 b52) (neg2 b59)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b36 : v 36 := u5x1 h.g38.c4927 b7 b44 b189 (neg2 b240)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9622 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 58 ∨ v 50 ∨ v 42 ∨ ¬ v 163 ∨ v 274 ∨ v 276 ∨ v 18 ∨ v 7 ∨ ¬ v 59 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b27 : ¬ v 27 := u4x1 h.g7.c596 (neg2 b26) (neg2 b58) (neg2 b59)
  have b199 : ¬ v 199 := u5x3 h.g37.c4784 b27 b132 (neg2 b163) b240
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d9623 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 352 ∨ v 296 ∨ v 324 ∨ v 380 ∨ v 52 ∨ ¬ v 240 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9624 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 163 ∨ ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u9x0 (d9620 v h) (neg2 b163) (neg2 b20) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b58 : v 58 := u5x4 h.g35.c4473 b18 b127 b42 b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4472 b18 b127 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b240 : v 240 := u11x0 (d9622 v h) (neg2 b58) b50 b42 (neg2 b163) b274 b276 b18 b7 (neg2 b59) b265
  have b49 : v 49 := u10x1 (d9621 v h) (neg2 b240) b57 b44 (neg2 b163) (neg2 b168) (neg2 b235) b7 (neg2 b59) b5
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b296 : ¬ v 296 := u3x0 h.g48.c6723 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b36 : v 36 := u5x1 h.g38.c4924 b7 (neg2 b168) b52 (neg2 b240)
  have b122 : ¬ v 122 := u8x0 (d9623 v h) b352 b296 b324 b380 b52 (neg2 b240) b50
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b35 : ¬ v 35 := u7x3 (d9441 v h) b122 b52 (neg2 b36) (neg2 b168) b230 (neg2 b163)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : ¬ v 158 := u6x2 (d8453 v h) b18 b50 (neg2 b163) b35 b5
  exact u2x2 h.g45.c6438 (neg2 b262) b158

theorem d9625 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u9x0 (d9620 v h) (neg2 b163) (neg2 b20) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : v 50 := u9x0 (d9624 v h) (neg2 b163) (neg2 b20) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b199 : v 199 := u5x3 h.g35.c4467 b18 b127 b42 b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  exact u10x10 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5

theorem d9626 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u8x0 (d9625 v h) (neg2 b20) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b19 : v 19 := u10x1 (d9462 v h) (neg2 b136) (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b189 : v 189 := u5x3 h.g38.c4919 b7 b36 (neg2 b168) b60
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d9627 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 35 ∨ v 57 ∨ ¬ v 8 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b189 : v 189 := u5x3 h.g38.c4919 b7 b36 (neg2 b168) b60
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d9629 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 6 ∨ ¬ v 19 ∨ ¬ v 199 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b122 : v 122 := u5x1 h.g37.c4713 b6 b43 (neg2 b199) (neg2 b235)
  exact u8x8 (d9260 v h) (neg2 b122) b294 b378 b322 b350 (neg2 b199) b43 b42

theorem d9630 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b20 : ¬ v 20 := u7x0 (d9626 v h) (neg2 b168) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b19 : v 19 := u10x1 (d9462 v h) (neg2 b136) (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b6 : ¬ v 6 := u7x0 (d9627 v h) (neg2 b35) b57 (neg2 b8) (neg2 b168) b7 (neg2 b59)
  have b41 : ¬ v 41 := u8x0 (d9629 v h) b6 (neg2 b19) (neg2 b199) (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x1 (d8040 v h) b204 b41 b57
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9631 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u6x0 (d9630 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b19 : v 19 := u10x1 (d9462 v h) (neg2 b136) (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b25 : ¬ v 25 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b27)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b49 : v 49 := u4x2 (d8028 v h) b25 b168 b57
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b189 : ¬ v 189 := u4x2 (d8025 v h) b168 b25 b57
  have b240 : v 240 := u8x1 (d9397 v h) b7 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  exact u4x4 (d9352 v h) (neg2 b19) (neg2 b36) (neg2 b20) b5

theorem d9633 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 41 ∨ v 49 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 158 ∨ ¬ v 27 ∨ v 194 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u3x3 h.g51.c7065 (neg2 b337) (neg2 b140) b22

theorem d9634 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 306 ∨ v 277 ∨ v 339 ∨ v 340 ∨ v 338 ∨ ¬ v 158 ∨ ¬ v 199 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u3x3 h.g51.c7065 (neg2 b337) (neg2 b140) b22

theorem d9635 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 194 ∨ ¬ v 262 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b57 : v 57 := u15x0 (d9633 v h) b41 b49 b310 b338 b366 (neg2 b158) (neg2 b27) b194 (neg2 b199) b168 (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b225 : ¬ v 225 := u4x3 (d8027 v h) b168 b25 b49
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b6 : v 6 := u12x0 (d9634 v h) b306 b277 b339 b340 b338 (neg2 b158) (neg2 b199) (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b204 : v 204 := u5x3 h.g41.c5343 b29 b132 b168 b61
  have b35 : v 35 := u5x1 h.g36.c4668 b5 b153 (neg2 b199) (neg2 b235)
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  exact u4x4 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d9636 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 41 ∨ v 49 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 27 ∨ ¬ v 262 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4686 b5 b43 (neg2 b199) (neg2 b235)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b53 : v 53 := u5x3 h.g41.c5403 b29 b37 b168 b61
  have b383 : ¬ v 383 := u3x0 h.g56.c7445 (neg2 b172) b61
  have b327 : ¬ v 327 := u3x0 h.g50.c6981 (neg2 b172) b61
  have b355 : ¬ v 355 := u3x0 h.g53.c7213 (neg2 b172) b61
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b50 : v 50 := u7x2 (d9030 v h) b51 b49 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b9 : v 9 := u5x0 h.g39.c5154 b37 b153 b189 b61
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d9637 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 20 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 194 ∨ ¬ v 262 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u14x0 (d9635 v h) b49 b310 b338 b366 b194 (neg2 b262) (neg2 b199) b168 (neg2 b235) (neg2 b17) b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b57 : v 57 := u14x0 (d9636 v h) (neg2 b41) b49 b310 b338 b366 (neg2 b27) (neg2 b262) (neg2 b199) b168 (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b35 : v 35 := u5x1 h.g36.c4686 b5 b43 (neg2 b199) (neg2 b235)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  exact u9x9 (d9476 v h) b153 b36 b58 b33 (neg2 b35) (neg2 b27) (neg2 b240) b7 (neg2 b158)

theorem d9638 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 240 ∨ ¬ v 58 ∨ v 230 ∨ ¬ v 49 ∨ ¬ v 20 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 194 ∨ v 163 ∨ ¬ v 235 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b13 : ¬ v 13 := u7x0 (d9386 v h) (neg2 b17) (neg2 b58) b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b122 : ¬ v 122 := u8x0 (d9623 v h) b352 b296 b324 b380 b52 (neg2 b240) b50
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u4x1 (d7984 v h) b230 b41 b194
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b196 : v 196 := u15x1 (d9390 v h) b19 b381 b353 b312 b340 b310 b338 b366 (neg2 b58) (neg2 b235) b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b51 : v 51 := u4x2 (d8328 v h) (neg2 b90) b50 b105
  have b6 : v 6 := u12x0 (d9634 v h) b306 b277 b339 b340 b338 (neg2 b158) (neg2 b199) (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  exact u4x4 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d9639 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u6x0 (d9631 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u6x0 (d9630 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u14x0 (d9637 v h) (neg2 b20) b310 b338 b366 b194 (neg2 b262) (neg2 b199) b168 (neg2 b235) (neg2 b17) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b230 : ¬ v 230 := u5x4 h.g35.c4454 b18 b127 b163 b50
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b240 : v 240 := u5x4 h.g35.c4534 b26 b132 b168 b50
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b122 : ¬ v 122 := u8x0 (d9623 v h) b352 b296 b324 b380 b52 (neg2 b240) b50
  have b41 : v 41 := u15x0 (d9638 v h) (neg2 b240) (neg2 b58) b230 (neg2 b49) (neg2 b20) b310 b338 b366 b194 b163 (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : v 36 := u5x1 h.g38.c4933 b7 b44 b52 (neg2 b240)
  have b8 : v 8 := u5x0 h.g38.c4960 b122 b44 b52 (neg2 b240)
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b196 : v 196 := u15x1 (d9390 v h) b19 b381 b353 b312 b340 b310 b338 b366 (neg2 b58) (neg2 b235) b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : ¬ v 102 := u3x0 h.g22.c3108 (neg2 b90) b50
  exact u2x2 (d7933 v h) b101 b102

theorem d9640 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 204 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 194 ∨ ¬ v 262 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ ¬ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u14x0 (d9635 v h) b49 b310 b338 b366 b194 (neg2 b262) (neg2 b199) b168 (neg2 b235) (neg2 b17) b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b57 : v 57 := u14x0 (d9636 v h) (neg2 b41) b49 b310 b338 b366 (neg2 b27) (neg2 b262) (neg2 b199) b168 (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b35 : v 35 := u5x1 h.g36.c4686 b5 b43 (neg2 b199) (neg2 b235)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  exact u5x5 h.g41.c5406 b29 b37 (neg2 b172) b204 b61

theorem d9641 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b235 : v 235 := u6x0 (d9614 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u6x0 (d9630 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u6x0 (d9631 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b20 : ¬ v 20 := u6x0 (d9639 v h) (neg2 b17) b18 b7 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b49 : v 49 := u14x0 (d9640 v h) b204 b310 b338 b366 b194 (neg2 b262) (neg2 b199) b168 (neg2 b235) (neg2 b17) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  exact u15x15 (d9390 v h) b19 b196 b381 b353 b312 b340 b310 b338 b366 (neg2 b58) (neg2 b235) b163 (neg2 b49) (neg2 b2) (neg2 b1)

theorem d9642 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 19 ∨ v 310 ∨ ¬ v 276 ∨ ¬ v 199 ∨ v 42 ∨ ¬ v 41 ∨ v 305 ∨ v 277 ∨ ¬ v 163 ∨ ¬ v 3 ∨ v 309 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b102 : v 102 := u11x0 (d9591 v h) b279 b311 b310 b278 b277 (neg2 b276) b309 (neg2 b3) b105 (neg2 b1)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : v 72 := u5x4 h.g17.c2240 b42 b45 b46 b71
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d9643 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 310 ∨ v 57 ∨ ¬ v 199 ∨ ¬ v 50 ∨ ¬ v 41 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 262 ∨ ¬ v 168 ∨ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b6 : v 6 := u14x0 (d9642 v h) b19 b310 (neg2 b276) (neg2 b199) b42 (neg2 b41) b305 b277 (neg2 b163) (neg2 b3) b309 b5 (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b8 : ¬ v 8 := u7x3 (d9627 v h) (neg2 b6) (neg2 b35) b57 (neg2 b168) b7 (neg2 b59)
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b204 : v 204 := u20x0 (d9598 v h) b19 b25 b240 b306 b305 (neg2 b276) (neg2 b3) b309 b379 b351 b323 b89 (neg2 b50) (neg2 b41) (neg2 b163) (neg2 b199) b132 (neg2 b2) (neg2 b1)
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  exact u4x4 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59) (neg2 b60)

theorem d9644 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 57 ∨ ¬ v 20 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b189 : v 189 := u5x3 h.g38.c4919 b7 b36 (neg2 b168) b60
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d9645 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 199 ∨ ¬ v 50 ∨ ¬ v 41 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 262 ∨ ¬ v 168 ∨ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u7x0 (d9644 v h) b57 (neg2 b20) (neg2 b168) b7 (neg2 b59) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u16x16 (d9643 v h) b19 b310 b57 (neg2 b199) (neg2 b50) (neg2 b41) b379 b351 b323 b89 b262 (neg2 b168) b17 b7 (neg2 b2) (neg2 b1)

theorem d9646 (v : Nat → Prop) (h : Inputs v) : v 310 ∨ v 6 ∨ ¬ v 199 ∨ ¬ v 41 ∨ v 262 ∨ ¬ v 168 ∨ v 17 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b310 : ¬ v 310 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b19 : v 19 := u14x1 (d9642 v h) b6 b310 (neg2 b276) (neg2 b199) b42 (neg2 b41) b305 b277 (neg2 b163) (neg2 b3) b309 b5 (neg2 b1)
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b204 : ¬ v 204 := u5x3 h.g38.c4913 b7 b36 b153 b60
  have b189 : v 189 := u5x3 h.g38.c4919 b7 b36 (neg2 b168) b60
  have b26 : v 26 := u5x0 h.g36.c4546 b132 b42 b204 b240
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b11 : ¬ v 11 := u8x0 (d9443 v h) b204 (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b102 : v 102 := u11x0 (d9591 v h) b279 b311 b310 b278 b277 (neg2 b276) b309 (neg2 b3) b105 (neg2 b1)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d9647 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 262 ∨ ¬ v 168 ∨ v 235 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4492 b18 (neg2 b122) b42 b235
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b57 : v 57 := u14x0 (d9645 v h) (neg2 b199) (neg2 b50) (neg2 b41) b379 b351 b323 b89 b262 (neg2 b168) b17 b7 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b310 : v 310 := u10x0 (d9646 v h) b6 (neg2 b199) (neg2 b41) b262 (neg2 b168) b17 b7 (neg2 b2) (neg2 b1)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b30 : ¬ v 30 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b27)
  have b204 : ¬ v 204 := u5x3 h.g38.c4913 b7 b36 b153 b60
  exact u5x5 h.g42.c5677 b30 b132 (neg2 b176) b204 b62

theorem d9648 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 240 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u8x1 (d9347 v h) (neg2 b25) b7 (neg2 b42) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d9649 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 204 ∨ ¬ v 122 ∨ ¬ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b299 : ¬ v 299 := u3x0 h.g48.c6748 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b57 : v 57 := u4x1 (d9126 v h) b60 (neg2 b204) (neg2 b168)
  have b298 : v 298 := u10x1 (d9191 v h) b60 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  exact u3x3 h.g48.c6738 (neg2 b298) (neg2 b122) b58

theorem d9650 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 168 ∨ v 235 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b49 : v 49 := u8x0 (d9647 v h) b262 (neg2 b168) b235 b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b25 : ¬ v 25 := u7x0 (d9648 v h) b240 (neg2 b42) (neg2 b49) b7 (neg2 b2) (neg2 b1)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b60 : v 60 := u6x0 (d9649 v h) (neg2 b204) (neg2 b122) (neg2 b168) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b36 : v 36 := u7x2 (d9308 v h) (neg2 b204) b25 b28 b153 b7 (neg2 b168)
  have b35 : ¬ v 35 := u4x0 h.g8.c686 (neg2 b36) (neg2 b59) (neg2 b60)
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9651 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 235 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : v 262 := u7x0 (d9650 v h) (neg2 b168) b235 b18 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b163 : v 163 := u6x0 (d9527 v h) (neg2 b50) b235 b49 (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b36 : v 36 := u5x1 h.g38.c4919 b7 (neg2 b168) b189 b60
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9652 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 19 ∨ ¬ v 204 ∨ v 153 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  exact u5x5 h.g38.c4913 b7 b36 b153 (neg2 b204) b60

theorem d9653 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 25 ∨ v 240 ∨ ¬ v 50 ∨ v 168 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  exact u5x5 h.g44.c6322 b32 b132 b168 b56 b240

theorem d9654 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 50 ∨ v 49 ∨ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b13 : ¬ v 13 := u8x0 (d9460 v h) (neg2 b25) b168 (neg2 b50) b240 b132 (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u8x0 (d9653 v h) (neg2 b25) b240 (neg2 b50) b168 b132 (neg2 b2) (neg2 b1)
  have b11 : v 11 := u4x0 (d7924 v h) b13 b7 b15
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d9655 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 122 ∨ v 348 ∨ v 376 ∨ v 320 ∨ v 53 ∨ ¬ v 9 ∨ v 313 ∨ ¬ v 158 ∨ ¬ v 240 ∨ ¬ v 41 ∨ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b204 : v 204 := u8x3 (d9613 v h) (neg2 b25) b53 (neg2 b9) b168 b132 (neg2 b2) (neg2 b1)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b44 : v 44 := u7x0 (d9105 v h) (neg2 b204) b320 b348 b376 b292 (neg2 b240)
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  exact u4x4 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b41) (neg2 b44)

theorem d9657 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 44 ∨ v 53 ∨ v 313 ∨ ¬ v 136 ∨ ¬ v 158 ∨ ¬ v 240 ∨ ¬ v 41 ∨ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b204 : v 204 := u8x3 (d9613 v h) (neg2 b25) b53 (neg2 b9) b168 b132 (neg2 b2) (neg2 b1)
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7097 (neg2 b136) b29
  have b369 : ¬ v 369 := u3x0 h.g54.c7329 (neg2 b136) b29
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9658 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 21 ∨ v 53 ∨ ¬ v 267 ∨ ¬ v 9 ∨ v 313 ∨ ¬ v 158 ∨ ¬ v 240 ∨ v 42 ∨ v 49 ∨ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b29 : v 29 := u5x0 h.g41.c5349 b132 b168 b53 b61
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b204 : v 204 := u5x3 h.g36.c4548 b26 b132 b42 b58
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b28) (neg2 b29)

theorem d9659 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 235 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u6x0 (d9651 v h) b235 b18 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b194 : ¬ v 194 := u5x3 h.g35.c4468 b18 b127 b42 b235
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b240 : v 240 := u7x0 (d9654 v h) (neg2 b50) b49 b168 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b21 : v 21 := u5x0 h.g40.c5284 b127 b45 b53 b235
  have b320 : ¬ v 320 := u3x0 h.g50.c6923 (neg2 b136) b45
  have b376 : ¬ v 376 := u3x0 h.g55.c7387 (neg2 b136) b45
  have b348 : ¬ v 348 := u3x0 h.g52.c7155 (neg2 b136) b45
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b25 : v 25 := u14x0 (d9658 v h) (neg2 b21) b53 (neg2 b267) (neg2 b9) b313 (neg2 b158) (neg2 b240) b42 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b122 : ¬ v 122 := u15x1 (d9655 v h) (neg2 b25) b348 b376 b320 b53 (neg2 b9) b313 (neg2 b158) (neg2 b240) (neg2 b41) b168 b7 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u12x1 (d9657 v h) (neg2 b25) b53 b313 (neg2 b136) (neg2 b158) (neg2 b240) (neg2 b41) b168 b7 (neg2 b2) (neg2 b1)
  have b61 : v 61 := u5x4 h.g41.c5367 b29 b132 b45 b53
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9660 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b168 : ¬ v 168 := u6x0 (d9651 v h) b235 b18 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b49 : v 49 := u6x0 (d9659 v h) b235 b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : v 163 := u5x2 h.g35.c4453 b18 b127 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b11 : v 11 := u9x1 (d9432 v h) b7 (neg2 b42) b262 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b276 : v 276 := u5x2 (d9413 v h) b262 b7 b274 b270
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b30 : v 30 := u5x0 h.g42.c5672 b132 b168 b54 b240
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d9661 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 49 ∨ ¬ v 168 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b270 : v 270 := u5x4 (d9413 v h) b262 b7 b276 b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b41 : v 41 := u12x0 (d9581 v h) b17 (neg2 b235) b365 b309 b337 b7 b199 b158 b49 b5 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b58 : v 58 := u5x4 h.g35.c4494 b18 (neg2 b122) b42 b199
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b19 : ¬ v 19 := u7x0 (d9644 v h) b57 (neg2 b20) (neg2 b168) b7 (neg2 b59) b5
  have b240 : v 240 := u5x4 h.g36.c4552 b26 b132 b42 b50
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9662 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 168 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : v 262 := u7x0 (d9661 v h) b49 (neg2 b168) b18 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b36 : v 36 := u5x1 h.g38.c4917 b7 (neg2 b168) b189 b225
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u5x5 h.g41.c5388 b29 (neg2 b136) b45 b204 b61

theorem d9663 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 35 ∨ ¬ v 262 ∨ v 49 ∨ ¬ v 168 ∨ v 17 ∨ v 7 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b6 : ¬ v 6 := u7x0 (d9627 v h) (neg2 b35) b57 (neg2 b8) (neg2 b168) b7 (neg2 b59)
  exact u3x3 h.g45.c6440 (neg2 b262) (neg2 b163) b6

theorem d9664 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 168 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : v 262 := u7x0 (d9661 v h) b49 (neg2 b168) b18 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b41 : v 41 := u7x0 (d9662 v h) b49 (neg2 b168) b18 b7 (neg2 b2) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b320 : ¬ v 320 := u3x0 h.g50.c6923 (neg2 b136) b45
  have b376 : ¬ v 376 := u3x0 h.g55.c7387 (neg2 b136) b45
  have b348 : ¬ v 348 := u3x0 h.g52.c7155 (neg2 b136) b45
  have b57 : v 57 := u8x0 (d9663 v h) (neg2 b35) (neg2 b262) b49 (neg2 b168) b17 b7 (neg2 b59)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  exact u5x5 h.g26.c3556 (neg2 b168) b164 b165 b166 b167

theorem d9665 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 168 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u6x0 (d9664 v h) (neg2 b168) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b19 : ¬ v 19 := u7x0 (d9644 v h) b57 (neg2 b20) (neg2 b168) b7 (neg2 b59) b5
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g8.c702 (neg2 b41) (neg2 b49) (neg2 b51)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b58 : v 58 := u5x4 h.g35.c4494 b18 (neg2 b122) b42 b199
  have b240 : v 240 := u11x0 (d9622 v h) (neg2 b58) b50 b42 (neg2 b163) b274 b276 b18 b7 (neg2 b59) b265
  have b35 : v 35 := u5x1 h.g36.c4683 b5 b43 b189 (neg2 b235)
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9666 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b49 : v 49 := u6x0 (d9664 v h) (neg2 b168) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b262 : v 262 := u6x0 (d9665 v h) (neg2 b168) b18 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b20 : ¬ v 20 := u7x2 (d9644 v h) (neg2 b19) b57 (neg2 b168) b7 (neg2 b59) b5
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b6 : ¬ v 6 := u7x0 (d9627 v h) (neg2 b35) b57 (neg2 b8) (neg2 b168) b7 (neg2 b59)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  have b240 : v 240 := u12x0 (d9332 v h) (neg2 b19) (neg2 b21) b61 (neg2 b136) (neg2 b199) (neg2 b235) b132 (neg2 b158) (neg2 b49) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b3 : ¬ v 3 := u4x0 h.g3.c311 (neg2 b8) (neg2 b49) (neg2 b52)
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b10 : v 10 := u5x0 h.g40.c5224 (neg2 b136) b45 b194 b230
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d9667 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 270 ∨ v 276 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b274 : v 274 := u5x3 (d9413 v h) b262 b7 b276 b270
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : ¬ v 163 := u3x1 h.g46.c6540 (neg2 b274) b5
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d9668 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 50 ∨ v 58 ∨ ¬ v 43 ∨ ¬ v 57 ∨ v 49 ∨ ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 267 ∨ ¬ v 262 ∨ ¬ v 235 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b26 : ¬ v 26 := u4x0 h.g6.c568 (neg2 b27) (neg2 b50) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b204 : v 204 := u5x3 h.g36.c4548 b26 b132 b42 b58
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  exact u7x7 (d9652 v h) (neg2 b20) (neg2 b19) (neg2 b204) b153 b7 (neg2 b59) b5

theorem d9669 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 163 ∨ ¬ v 50 ∨ ¬ v 57 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 168 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b29 : v 29 := u5x0 h.g41.c5349 b132 b168 b53 b61
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d9670 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 240 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 58 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 27 ∨ ¬ v 158 ∨ v 168 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b204 : v 204 := u5x3 h.g35.c4530 b26 b132 b168 b58
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  exact u4x4 h.g6.c546 (neg2 b27) (neg2 b28) (neg2 b43) (neg2 b44)

theorem d9671 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 43 ∨ v 225 ∨ ¬ v 19 ∨ v 189 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  exact u5x5 h.g38.c4926 b7 b36 b44 b189 b225

theorem d9672 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 204 ∨ ¬ v 10 ∨ ¬ v 172 ∨ ¬ v 57 ∨ ¬ v 35 ∨ ¬ v 27 ∨ v 189 ∨ v 168 ∨ v 132 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b37 : v 37 := u5x1 h.g40.c5163 b9 (neg2 b172) b189 b61
  have b29 : v 29 := u5x0 h.g41.c5343 b132 b168 b204 b61
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d9673 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u5x0 (d9666 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b163 : ¬ v 163 := u14x0 (d9668 v h) (neg2 b50) b58 (neg2 b43) (neg2 b57) b49 (neg2 b19) (neg2 b27) (neg2 b267) (neg2 b262) (neg2 b235) b7 (neg2 b59) b5
  have b136 : ¬ v 136 := u10x0 (d9669 v h) b163 (neg2 b50) (neg2 b57) (neg2 b19) (neg2 b27) b168 b132 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b26 : v 26 := u12x0 (d9670 v h) (neg2 b240) b369 b341 b313 b58 (neg2 b43) b41 (neg2 b27) (neg2 b158) b168 b7
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b20 : ¬ v 20 := u7x0 (d9671 v h) (neg2 b43) b225 (neg2 b19) b189 b7 b5
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b3 : ¬ v 3 := u11x0 (d9672 v h) b204 (neg2 b10) (neg2 b172) (neg2 b57) (neg2 b35) (neg2 b27) b189 b168 b132 (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b56 : ¬ v 56 := u8x0 (d9061 v h) (neg2 b36) b189 b153 (neg2 b52) b225 (neg2 b50) (neg2 b2)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b55 : v 55 := u5x3 h.g19.c2582 b51 b73 b74 b56
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c665 (neg2 b36) (neg2 b52) (neg2 b55)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d9674 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 42 ∨ ¬ v 41 ∨ v 49 ∨ ¬ v 27 ∨ ¬ v 199 ∨ ¬ v 262 ∨ v 168 ∨ ¬ v 235 ∨ v 17 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b376 : ¬ v 376 := u3x0 h.g55.c7387 (neg2 b136) b45
  have b348 : ¬ v 348 := u3x0 h.g52.c7155 (neg2 b136) b45
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d9675 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u5x0 (d9666 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b41 : v 41 := u6x0 (d9673 v h) b49 b18 b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b57 : v 57 := u12x0 (d9674 v h) b42 (neg2 b41) b49 (neg2 b27) (neg2 b199) (neg2 b262) b168 (neg2 b235) b17 b5 (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b225 : ¬ v 225 := u4x3 (d8027 v h) b168 b25 b49
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  exact u2x2 h.g22.c3184 (neg2 b112) b80

theorem d9676 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 3 ∨ ¬ v 240 ∨ v 370 ∨ v 314 ∨ v 342 ∨ v 57 ∨ ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 267 ∨ v 168 ∨ v 276 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  exact u4x4 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27) (neg2 b28)

theorem d9677 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 163 ∨ ¬ v 58 ∨ ¬ v 49 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  have b29 : v 29 := u5x0 h.g41.c5376 (neg2 b136) b168 b53 b61
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d9678 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 19 ∨ v 189 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  exact u5x5 h.g38.c4928 b7 b36 b44 b189 b60

theorem d9679 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u5x0 (d9666 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : v 49 := u5x0 (d9675 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b240 : v 240 := u5x4 h.g35.c4534 b26 b132 b168 b50
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b163 : ¬ v 163 := u14x0 (d9676 v h) (neg2 b3) (neg2 b240) b370 b314 b342 b57 (neg2 b19) (neg2 b27) (neg2 b267) b168 b276 b7 b5
  have b136 : ¬ v 136 := u9x0 (d9677 v h) b163 (neg2 b58) (neg2 b49) (neg2 b19) (neg2 b27) b168 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b20 : ¬ v 20 := u7x0 (d9678 v h) (neg2 b43) (neg2 b19) b189 b7 (neg2 b59) b5
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b8 : ¬ v 8 := u4x1 h.g3.c311 (neg2 b3) (neg2 b49) (neg2 b52)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b67 : ¬ v 67 := u7x0 (d8615 v h) b232 b196 (neg2 b235) b51 (neg2 b199) b5
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b22 : v 22 := u5x2 h.g12.c1346 b17 b21 b67 b68
  have b38 : v 38 := u5x2 h.g15.c1834 b33 b37 b67 b68
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d9680 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u5x0 (d9666 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : v 49 := u5x0 (d9675 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b240 : v 240 := u5x4 h.g35.c4534 b26 b132 b168 b50
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b3 : ¬ v 3 := u14x1 (d9676 v h) (neg2 b163) (neg2 b240) b370 b314 b342 b57 (neg2 b19) (neg2 b27) (neg2 b267) b168 b276 b7 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  exact u8x8 (d9613 v h) (neg2 b25) b53 (neg2 b9) b204 b168 b132 (neg2 b2) (neg2 b1)

theorem d9681 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 42 ∨ ¬ v 240 ∨ v 57 ∨ ¬ v 19 ∨ v 189 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b43 : ¬ v 43 := u7x1 (d9678 v h) (neg2 b20) (neg2 b19) b189 b7 (neg2 b59) b5
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b327 : ¬ v 327 := u3x0 h.g50.c6977 (neg2 b153) b57
  have b299 : ¬ v 299 := u3x0 h.g48.c6745 (neg2 b153) b57
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b204 : ¬ v 204 := u10x9 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d9682 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u5x0 (d9641 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b235 : v 235 := u5x0 (d9660 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u5x0 (d9666 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b49 : v 49 := u5x0 (d9675 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b240 : v 240 := u5x4 h.g35.c4534 b26 b132 b168 b50
  have b41 : v 41 := u5x0 (d9679 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b163 : ¬ v 163 := u5x0 (d9680 v h) b18 b7 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u12x0 (d9681 v h) b42 (neg2 b240) b57 (neg2 b19) b189 (neg2 b199) b168 (neg2 b235) b7 (neg2 b59) b5
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b44 : ¬ v 44 := u4x1 h.g8.c703 (neg2 b41) (neg2 b49) (neg2 b52)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b294 : ¬ v 294 := u3x0 h.g47.c6706 (neg2 b240) b44
  have b36 : v 36 := u5x1 h.g38.c4927 b7 b44 b189 (neg2 b240)
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  exact u11x11 (d9392 v h) (neg2 b41) (neg2 b36) b122 (neg2 b27) (neg2 b25) (neg2 b52) (neg2 b240) (neg2 b35) b194 b230 (neg2 b49)

theorem d9683 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 43 ∨ v 19 ∨ v 50 ∨ v 320 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 309 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d9684 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 262 ∨ ¬ v 163 ∨ ¬ v 41 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u14x2 (d9645 v h) b57 (neg2 b199) (neg2 b41) b379 b351 b323 b89 b262 (neg2 b168) b17 b7 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u7x0 (d9644 v h) b57 (neg2 b20) (neg2 b168) b7 (neg2 b59) b5
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b6 : v 6 := u14x0 (d9642 v h) b19 b310 (neg2 b276) (neg2 b199) b42 (neg2 b41) b305 b277 (neg2 b163) (neg2 b3) b309 b5 (neg2 b1)
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b248 : v 248 := u9x0 (d9683 v h) b43 b19 b50 b320 (neg2 b163) (neg2 b199) b309 b5
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b204 : v 204 := u8x1 (d9443 v h) (neg2 b11) (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b60 : v 60 := u6x0 (d9649 v h) (neg2 b204) (neg2 b122) (neg2 b168) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  exact u4x4 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59) (neg2 b60)

theorem d9685 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 163 ∨ v 153 ∨ ¬ v 41 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b57 : v 57 := u13x0 (d9684 v h) b262 (neg2 b163) (neg2 b41) b379 b351 b323 b89 (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b310 : v 310 := u10x0 (d9646 v h) b6 (neg2 b199) (neg2 b41) b262 (neg2 b168) b17 b7 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u3x2 h.g49.c6838 (neg2 b310) (neg2 b163)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  have b204 : ¬ v 204 := u7x2 (d9652 v h) (neg2 b20) (neg2 b19) b153 b7 (neg2 b59) b5
  exact u5x5 h.g36.c4600 b26 b34 b42 b204 b240

theorem d9686 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 262 ∨ ¬ v 163 ∨ v 49 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 17 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b35 : ¬ v 35 := u8x1 (d9663 v h) b57 (neg2 b262) b49 (neg2 b168) b17 b7 (neg2 b59)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9687 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ ¬ v 57 ∨ ¬ v 262 ∨ ¬ v 163 ∨ v 153 ∨ ¬ v 41 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b189 : v 189 := u5x3 h.g38.c4919 b7 b36 (neg2 b168) b60
  have b204 : ¬ v 204 := u5x3 h.g38.c4920 b7 b36 (neg2 b168) b225
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b240 : ¬ v 240 := u9x6 (d9476 v h) b153 b36 b58 b33 (neg2 b35) (neg2 b27) b7 (neg2 b158)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b11 : ¬ v 11 := u8x0 (d9443 v h) b204 (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g41.c5388 b29 (neg2 b136) b45 b204 b61

theorem d9688 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 168 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b262 : v 262 := u13x0 (d9685 v h) (neg2 b163) b153 (neg2 b41) b379 b351 b323 b89 (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b57 : v 57 := u10x0 (d9686 v h) (neg2 b262) (neg2 b163) b49 (neg2 b168) (neg2 b199) b17 b7 (neg2 b59) b5
  have b225 : v 225 := u11x0 (d9687 v h) (neg2 b57) (neg2 b262) (neg2 b163) b153 (neg2 b41) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  exact u4x4 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d9689 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 240 ∨ ¬ v 49 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b42 : ¬ v 42 := u7x2 (d9648 v h) (neg2 b25) b240 (neg2 b49) b7 (neg2 b2) (neg2 b1)
  exact u5x5 h.g36.c4552 b26 b132 b42 b50 b240

theorem d9690 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 25 ∨ ¬ v 27 ∨ v 153 ∨ ¬ v 20 ∨ ¬ v 163 ∨ ¬ v 122 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u6x0 (d9649 v h) (neg2 b204) (neg2 b122) (neg2 b168) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u7x1 (d9652 v h) (neg2 b20) (neg2 b204) b153 b7 (neg2 b59) b5
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b36 : v 36 := u7x2 (d9308 v h) (neg2 b204) b25 b28 b153 b7 (neg2 b168)
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b35 : ¬ v 35 := u4x0 h.g8.c686 (neg2 b36) (neg2 b59) (neg2 b60)
  exact u5x5 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199) b225

theorem d9691 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b25 : ¬ v 25 := u6x0 (d9689 v h) b240 (neg2 b49) b7 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u12x0 (d9690 v h) b25 (neg2 b27) b153 (neg2 b20) (neg2 b163) (neg2 b122) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b19 : ¬ v 19 := u9x6 (d9522 v h) b240 b42 (neg2 b163) (neg2 b199) (neg2 b18) b50 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u10x1 (d9646 v h) b310 (neg2 b199) (neg2 b41) b262 (neg2 b168) b17 b7 (neg2 b2) (neg2 b1)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u9x9 (d9683 v h) b248 b43 b19 b50 b320 (neg2 b163) (neg2 b199) b309 b5

theorem d9693 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 49 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b15 : ¬ v 15 := u6x0 (d9395 v h) b235 b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d9694 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 60 ∨ ¬ v 6 ∨ ¬ v 163 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 199 ∨ v 17 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u5x1 h.g38.c4919 b7 (neg2 b168) b189 b60
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9695 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b49 : v 49 := u6x0 (d9688 v h) (neg2 b168) b235 b7 (neg2 b2) (neg2 b1)
  have b262 : v 262 := u7x0 (d9691 v h) (neg2 b49) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b189 : v 189 := u10x0 (d9694 v h) b60 (neg2 b6) (neg2 b163) (neg2 b8) (neg2 b168) (neg2 b199) b17 b7 b5
  have b153 : ¬ v 153 := u5x2 h.g33.c4215 b17 b127 (neg2 b189) b235
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b41 : v 41 := u4x2 (d8014 v h) b17 b235 (neg2 b189)
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b225 : v 225 := u11x0 (d9687 v h) (neg2 b57) (neg2 b262) (neg2 b163) b153 (neg2 b41) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9696 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 42 ∨ v 49 ∨ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b50 : ¬ v 50 := u7x1 (d9654 v h) b240 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d9697 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 35 ∨ v 50 ∨ v 293 ∨ ¬ v 6 ∨ ¬ v 158 ∨ v 313 ∨ ¬ v 136 ∨ ¬ v 240 ∨ v 153 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b58 : v 58 := u5x4 h.g36.c4545 b26 b132 (neg2 b158) b50
  have b341 : ¬ v 341 := u3x0 h.g52.c7097 (neg2 b136) b29
  have b369 : ¬ v 369 := u3x0 h.g54.c7329 (neg2 b136) b29
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b204 : v 204 := u5x3 h.g41.c5388 b29 (neg2 b136) b45 b61
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b44 : ¬ v 44 := u4x3 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b41)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b122 : v 122 := u5x1 h.g38.c4957 b8 b44 (neg2 b204) (neg2 b240)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  exact u8x8 (d9066 v h) (neg2 b122) b44 b293 b377 b349 b321 b42 (neg2 b240)

theorem d9698 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b240 : v 240 := u7x0 (d9696 v h) b42 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b208 : ¬ v 208 := u5x3 h.g40.c5308 b21 (neg2 b136) b45 b235
  have b53 : v 53 := u5x3 h.g40.c5284 b21 b127 b45 b235
  have b293 : ¬ v 293 := u2x0 h.g47.c6694 b208
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b25 : ¬ v 25 := u14x0 (d9697 v h) (neg2 b35) b50 b293 (neg2 b6) (neg2 b158) b313 (neg2 b136) (neg2 b240) b153 (neg2 b41) b7 (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b204 : v 204 := u5x3 h.g41.c5388 b29 (neg2 b136) b45 b61
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b60 : ¬ v 60 := u4x3 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d9699 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 189 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b276 : v 276 := u5x2 (d9667 v h) b262 b270 b7 b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  have b19 : ¬ v 19 := u8x2 (d9428 v h) (neg2 b26) b272 (neg2 b199) (neg2 b18) b270 (neg2 b2) (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b27 : v 27 := u5x0 h.g37.c4775 b132 b168 (neg2 b199) b240
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b53 : v 53 := u5x3 h.g41.c5348 b29 b132 b168 (neg2 b244)
  have b55 : v 55 := u5x3 h.g43.c5997 b31 b132 b168 b240
  exact u4x4 h.g7.c668 (neg2 b37) (neg2 b39) (neg2 b53) (neg2 b55)

theorem d9700 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 19 ∨ v 57 ∨ v 41 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b262 : v 262 := u6x0 (d9699 v h) b189 b235 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b27 : v 27 := u5x0 h.g37.c4775 b132 b168 (neg2 b199) b240
  have b26 : v 26 := u5x0 h.g35.c4534 b132 b168 b50 b240
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b102 : v 102 := u11x0 (d9591 v h) b279 b311 b310 b278 b277 (neg2 b276) b309 (neg2 b3) b105 (neg2 b1)
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  exact u3x3 h.g29.c3785 (neg2 b203) (neg2 b84) b36

theorem d9701 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 276 ∨ v 57 ∨ v 41 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b45 : v 45 := u5x2 h.g40.c5284 b21 b127 b53 b235
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u8x1 (d9397 v h) b7 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b262 : v 262 := u6x0 (d9699 v h) b189 b235 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b58 : v 58 := u5x4 h.g36.c4545 b26 b132 (neg2 b158) b50
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b29 : v 29 := u5x0 h.g41.c5376 (neg2 b136) b168 b53 b61
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  exact u4x4 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d9702 (v : Nat → Prop) (h : Inputs v) : v 276 ∨ v 57 ∨ v 41 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : ¬ v 276 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b262 : v 262 := u6x0 (d9699 v h) b189 b235 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b240 : v 240 := u8x1 (d9397 v h) b7 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b172 : ¬ v 172 := u5x2 h.g40.c5275 b21 b127 b53 b235
  have b45 : v 45 := u5x2 h.g40.c5284 b21 b127 b53 b235
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b26 : v 26 := u8x0 (d9701 v h) b276 b57 b41 b235 b7 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b61 : v 61 := u5x4 h.g41.c5349 b29 b132 b168 b53
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g8.c747 (neg2 b44) (neg2 b45) (neg2 b61)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d9703 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 41 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : v 276 := u7x0 (d9702 v h) b57 b41 b235 b7 (neg2 b2) (neg2 b1)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b19 : v 19 := u8x1 (d9700 v h) (neg2 b276) b57 b41 b235 b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4775 b132 b168 (neg2 b199) b240
  have b26 : v 26 := u5x0 h.g35.c4534 b132 b168 b50 b240
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d9704 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 225 ∨ v 41 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b262 : v 262 := u6x0 (d9699 v h) b189 b235 b7 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4676 b5 (neg2 b163) (neg2 b199) b225
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u6x0 (d9703 v h) b41 b235 b7 (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b27 : v 27 := u5x0 h.g37.c4775 b132 b168 (neg2 b199) b240
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6823 (neg2 b308) (neg2 b244) b10

theorem d9705 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 49 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u5x5 h.g41.c5376 b29 (neg2 b136) b168 b53 b61

theorem d9706 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b262 : v 262 := u6x0 (d9699 v h) b189 b235 b7 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b57 : v 57 := u6x0 (d9703 v h) b41 b235 b7 (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b136 : ¬ v 136 := u7x0 (d9705 v h) (neg2 b26) (neg2 b57) (neg2 b49) b168 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b225 : v 225 := u7x1 (d9704 v h) (neg2 b276) b41 b235 b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4775 b132 b168 (neg2 b199) b240
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9707 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 41 ∨ ¬ v 49 ∨ v 168 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g35.c4534 b132 b168 b50 b240
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b15 : v 15 := u4x3 (d7897 v h) b11 b13 b5
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  exact u5x5 h.g44.c6322 b32 b132 b168 b56 b240

theorem d9708 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b168 : ¬ v 168 := u5x0 (d9695 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9698 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u6x0 (d9693 v h) (neg2 b49) b235 b7 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b41 : v 41 := u5x0 (d9706 v h) b235 b7 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u7x0 (d9707 v h) (neg2 b41) (neg2 b49) b168 b132 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d9709 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 199 ∨ v 49 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b158 : v 158 := u12x8 (d9581 v h) b41 b17 (neg2 b235) b365 b309 b337 b7 b199 b49 b5 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b19 : ¬ v 19 := u4x1 h.g5.c456 (neg2 b18) (neg2 b50) (neg2 b51)
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  exact u5x5 h.g36.c4674 b5 b35 (neg2 b163) b189 (neg2 b235)

theorem d9710 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 49 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b240 : v 240 := u8x0 (d9709 v h) b199 b49 b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b19 : ¬ v 19 := u4x0 h.g5.c462 (neg2 b20) (neg2 b51) (neg2 b52)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4665 b5 b153 b189 (neg2 b235)
  have b36 : v 36 := u5x1 h.g38.c4917 b7 (neg2 b168) b189 b225
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9711 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 158 ∨ ¬ v 199 ∨ ¬ v 57 ∨ v 49 ∨ v 41 ∨ v 269 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9712 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 52 ∨ ¬ v 240 ∨ ¬ v 158 ∨ v 58 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 132 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u5x3 h.g36.c4545 b26 b132 (neg2 b158) b58
  have b204 : v 204 := u5x3 h.g36.c4539 b26 b132 (neg2 b158) b58
  have b20 : ¬ v 20 := u4x1 h.g5.c457 (neg2 b18) (neg2 b50) (neg2 b52)
  exact u5x5 h.g39.c5029 b20 b127 (neg2 b168) (neg2 b204) (neg2 b240)

theorem d9713 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 52 ∨ ¬ v 8 ∨ ¬ v 262 ∨ v 49 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  exact u4x4 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d9714 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b199 : v 199 := u7x0 (d9710 v h) b49 b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b240 : v 240 := u9x0 (d9711 v h) (neg2 b158) (neg2 b199) (neg2 b57) b49 b41 b269 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b26 : v 26 := u9x0 (d9712 v h) (neg2 b52) (neg2 b240) (neg2 b158) b58 (neg2 b168) (neg2 b18) b132 b127
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b163 : ¬ v 163 := u6x0 (d9713 v h) (neg2 b52) (neg2 b8) (neg2 b262) b49 (neg2 b235)
  have b53 : v 53 := u5x3 h.g40.c5268 b21 b127 b163 b61
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x1 h.g8.c714 (neg2 b43) (neg2 b51) (neg2 b52)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  exact u5x5 h.g41.c5388 b29 (neg2 b136) b45 b204 b61

theorem d9715 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 199 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b49 : v 49 := u6x0 (d9714 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b27 : v 27 := u5x0 h.g37.c4788 b132 (neg2 b163) b51 (neg2 b235)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b35 : v 35 := u5x1 h.g36.c4680 b5 (neg2 b163) b51 (neg2 b235)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b225 : ¬ v 225 := u5x4 h.g33.c4222 b17 b127 b41 b199
  have b189 : ¬ v 189 := u5x3 h.g34.c4359 b25 b33 b41 b240
  have b204 : v 204 := u5x3 h.g34.c4356 b25 b33 b41 b240
  have b36 : v 36 := u5x1 h.g38.c4917 b7 (neg2 b168) b189 b225
  have b60 : ¬ v 60 := u4x3 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59)
  have b122 : ¬ v 122 := u6x2 (d9649 v h) b60 (neg2 b204) (neg2 b168) (neg2 b2) (neg2 b1)
  have b6 : v 6 := u5x0 h.g36.c4707 b122 (neg2 b163) b51 (neg2 b235)
  have b8 : v 8 := u5x0 h.g38.c4949 b122 (neg2 b168) (neg2 b204) b60
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9716 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 381 ∨ v 297 ∨ v 353 ∨ v 51 ∨ v 50 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  exact u8x8 (d9040 v h) (neg2 b122) b17 b381 b297 b353 b51 b50 b295

theorem d9717 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u6x0 (d9714 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b35 : v 35 := u5x1 h.g36.c4680 b5 (neg2 b163) b51 (neg2 b235)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b27 : v 27 := u5x0 h.g37.c4788 b132 (neg2 b163) b51 (neg2 b235)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b240 : v 240 := u7x0 (d9715 v h) b199 b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u7x0 (d9716 v h) b381 b297 b353 b51 b50 b17
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b6 : v 6 := u5x0 h.g36.c4707 b122 (neg2 b163) b51 (neg2 b235)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b36 : v 36 := u9x1 (d9476 v h) b153 b58 b33 (neg2 b35) (neg2 b27) (neg2 b240) b7 (neg2 b158)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9718 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u6x0 (d9714 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b199 : v 199 := u6x0 (d9717 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b262 : v 262 := u7x0 (d9691 v h) (neg2 b49) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u6x0 (d9689 v h) b240 (neg2 b49) b7 (neg2 b2) (neg2 b1)
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : v 45 := u5x2 h.g41.c5392 b29 (neg2 b136) b53 b240
  have b61 : ¬ v 61 := u4x3 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59)
  have b163 : v 163 := u5x2 h.g40.c5295 b21 (neg2 b136) b53 b61
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b60 : v 60 := u10x1 (d9694 v h) b189 (neg2 b6) (neg2 b163) (neg2 b8) (neg2 b168) (neg2 b199) b17 b7 b5
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d9719 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b240 : v 240 := u6x0 (d9718 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b49 : v 49 := u6x0 (d9714 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u6x0 (d9717 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b262 : v 262 := u7x0 (d9691 v h) (neg2 b49) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4785 b132 (neg2 b163) (neg2 b199) (neg2 b235)
  have b35 : v 35 := u5x1 h.g36.c4677 b5 (neg2 b163) (neg2 b199) (neg2 b235)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b57 : v 57 := u7x2 (d9627 v h) (neg2 b6) (neg2 b35) (neg2 b8) (neg2 b168) b7 (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : v 153 := u9x0 (d9476 v h) b36 b58 b33 (neg2 b35) (neg2 b27) (neg2 b240) b7 (neg2 b158)
  exact u3x3 h.g45.c6439 (neg2 b262) (neg2 b153) b3

theorem d9720 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b49 : v 49 := u6x0 (d9714 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b199 : v 199 := u6x0 (d9717 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b262 : v 262 := u7x0 (d9691 v h) (neg2 b49) (neg2 b168) (neg2 b199) b7 (neg2 b2) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b240 : v 240 := u6x0 (d9718 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u6x0 (d9719 v h) b41 (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b61 : v 61 := u5x4 h.g40.c5268 b21 b127 b163 b53
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b26 : v 26 := u5x0 h.g36.c4545 b132 (neg2 b158) b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b204 : v 204 := u5x3 h.g34.c4304 b25 b132 b41 b57
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  exact u4x4 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b59) (neg2 b60)

theorem d9721 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 240 ∨ ¬ v 163 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u5x0 (d9720 v h) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b270 : v 270 := u5x1 (d9667 v h) b262 b276 b7 b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b26 : v 26 := u5x0 h.g36.c4573 (neg2 b122) b42 b204 b240
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  exact u10x10 (d9444 v h) (neg2 b275) b368 b366 (neg2 b41) (neg2 b26) b240 b365 b7 (neg2 b2) (neg2 b1)

theorem d9722 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 49 ∨ ¬ v 266 ∨ ¬ v 168 ∨ ¬ v 235 ∨ v 17 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b52 : ¬ v 52 := u6x1 (d9713 v h) (neg2 b163) (neg2 b8) (neg2 b262) b49 (neg2 b235)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b36 : v 36 := u5x1 h.g38.c4925 b7 (neg2 b168) b52 b60
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  exact u5x5 h.g36.c4674 b5 b35 (neg2 b163) b189 (neg2 b235)

theorem d9723 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 266 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b262 : ¬ v 262 := u9x0 (d9722 v h) b49 (neg2 b266) (neg2 b168) (neg2 b235) b17 b7 (neg2 b59) b5
  have b240 : v 240 := u7x1 (d9721 v h) b262 (neg2 b163) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b19 : ¬ v 19 := u4x0 h.g5.c462 (neg2 b20) (neg2 b51) (neg2 b52)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9724 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 266 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u6x0 (d9723 v h) (neg2 b266) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b41 : v 41 := u5x0 (d9720 v h) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b262 : v 262 := u7x0 (d9721 v h) b240 (neg2 b163) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b136 : ¬ v 136 := u7x0 (d9314 v h) (neg2 b41) (neg2 b26) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  exact u10x10 (d9444 v h) (neg2 b275) b368 b366 (neg2 b41) (neg2 b26) b240 b365 b7 (neg2 b2) (neg2 b1)

theorem d9725 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 240 ∨ v 50 ∨ ¬ v 49 ∨ ¬ v 163 ∨ ¬ v 168 ∨ ¬ v 235 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g9.c770 (neg2 b51) (neg2 b52) (neg2 b59)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9726 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b49 : v 49 := u6x0 (d9723 v h) (neg2 b266) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b240 : v 240 := u6x0 (d9724 v h) (neg2 b266) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u10x0 (d9725 v h) (neg2 b240) b50 (neg2 b49) (neg2 b163) (neg2 b168) (neg2 b235) b7 (neg2 b59) b5
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9727 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 189 ∨ ¬ v 262 ∨ ¬ v 199 ∨ ¬ v 168 ∨ v 17 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b60 : v 60 := u10x1 (d9694 v h) b189 (neg2 b6) (neg2 b163) (neg2 b8) (neg2 b168) (neg2 b199) b17 b7 b5
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d9728 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 163 ∨ ¬ v 8 ∨ v 189 ∨ ¬ v 199 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 168 ∨ ¬ v 235 ∨ v 17 ∨ v 7 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b36 : v 36 := u5x1 h.g38.c4917 b7 (neg2 b168) b189 b225
  have b35 : v 35 := u5x1 h.g36.c4685 b5 b43 (neg2 b199) b225
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  exact u5x5 h.g37.c4713 b6 b122 b43 (neg2 b199) (neg2 b235)

theorem d9731 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 379 ∨ v 351 ∨ v 352 ∨ v 380 ∨ v 50 ∨ ¬ v 199 ∨ ¬ v 235 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d9732 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b41 : v 41 := u5x0 (d9720 v h) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b266 : ¬ v 266 := u5x0 (d9726 v h) (neg2 b168) b7 (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b163 : ¬ v 163 := u9x0 (d9727 v h) b189 (neg2 b262) (neg2 b199) (neg2 b168) b17 b7 (neg2 b59) b5
  have b49 : v 49 := u13x0 (d9728 v h) b163 (neg2 b8) b189 (neg2 b199) b42 (neg2 b41) (neg2 b168) (neg2 b235) b17 b7 (neg2 b59) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b244 : ¬ v 244 := u5x4 h.g40.c5312 b21 (neg2 b136) b45 b53
  have b61 : v 61 := u5x4 h.g40.c5313 b21 (neg2 b136) b45 b53
  have b294 : ¬ v 294 := u2x0 h.g47.c6702 b244
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b51 : v 51 := u9x0 (d9731 v h) b379 b351 b352 b380 b50 (neg2 b199) (neg2 b235) b5
  have b43 : ¬ v 43 := u4x1 h.g8.c702 (neg2 b41) (neg2 b49) (neg2 b51)
  have b35 : v 35 := u5x1 h.g36.c4686 b5 b43 (neg2 b199) (neg2 b235)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b6 : ¬ v 6 := u7x0 (d9627 v h) (neg2 b35) b57 (neg2 b8) (neg2 b168) b7 (neg2 b59)
  exact u5x5 h.g37.c4713 b6 b122 b43 (neg2 b199) (neg2 b235)

theorem d9733 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 230 ∨ v 49 ∨ v 296 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  exact u10x10 (d9211 v h) (neg2 b230) b324 b352 b296 b380 b379 b351 b323 b295 b50

theorem d9734 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b296 : ¬ v 296 := u2x0 h.g48.c6719 b172
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b45 : v 45 := u5x2 h.g40.c5280 b21 b127 b199 b61
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b240 : v 240 := u7x0 (d9696 v h) b42 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b50 : v 50 := u5x0 (d9733 v h) (neg2 b230) b49 b296 (neg2 b158)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b29 : v 29 := u5x0 h.g41.c5376 (neg2 b136) b168 b53 b61
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9735 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u6x0 (d9734 v h) b49 b199 b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b240 : v 240 := u7x0 (d9696 v h) b42 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b61 : v 61 := u5x4 h.g40.c5280 b21 b127 b45 b199
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  exact u4x4 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59) (neg2 b60)

theorem d9736 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u5x0 (d9735 v h) b199 b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b26 : ¬ v 26 := u7x1 (d9705 v h) (neg2 b136) (neg2 b57) (neg2 b49) b168 (neg2 b2) (neg2 b1)
  exact u5x5 h.g35.c4536 b26 b132 b168 b50 b58

theorem d9737 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b49 : v 49 := u5x0 (d9735 v h) b199 b7 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u8x1 (d9397 v h) b7 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b57 : ¬ v 57 := u5x0 (d9736 v h) b199 b7 (neg2 b2) (neg2 b1)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b61 : v 61 := u5x4 h.g40.c5280 b21 b127 b45 b199
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  exact u4x4 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59) (neg2 b60)

theorem d9738 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 19 ∨ ¬ v 199 ∨ ¬ v 235 ∨ v 17 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u8x8 (d9385 v h) b17 b19 b310 b338 b366 (neg2 b235) (neg2 b199) b5

theorem d9739 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 225 ∨ ¬ v 199 ∨ ¬ v 158 ∨ ¬ v 235 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b153 : v 153 := u5x2 h.g36.c4667 b5 b35 (neg2 b199) b225
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  exact u11x11 (d8652 v h) (neg2 b235) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5

theorem d9740 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 41 ∨ v 49 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b35 : v 35 := u7x0 (d9739 v h) b225 (neg2 b199) (neg2 b158) (neg2 b235) b5 (neg2 b2)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b240 : v 240 := u9x0 (d9711 v h) (neg2 b158) (neg2 b199) (neg2 b57) b49 b41 b269 (neg2 b2) (neg2 b1)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b26 : v 26 := u12x0 (d9670 v h) (neg2 b240) b369 b341 b313 b58 (neg2 b43) b41 (neg2 b27) (neg2 b158) b168 b7
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b163 : ¬ v 163 := u6x0 (d9738 v h) b19 (neg2 b199) (neg2 b235) b17 b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u8x2 (d9032 v h) (neg2 b158) (neg2 b240) b379 b351 b323 b50 b295
  have b44 : ¬ v 44 := u4x1 h.g8.c714 (neg2 b43) (neg2 b51) (neg2 b52)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  exact u5x5 h.g38.c4927 b7 b36 b44 b189 (neg2 b240)

theorem d9741 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 50 ∨ v 163 ∨ ¬ v 57 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  exact u5x5 h.g40.c5295 b21 (neg2 b136) b163 b53 b61

theorem d9742 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b240 : v 240 := u9x0 (d9711 v h) (neg2 b158) (neg2 b199) (neg2 b57) b49 b41 b269 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b26 : v 26 := u12x0 (d9670 v h) (neg2 b240) b369 b341 b313 b58 (neg2 b43) b41 (neg2 b27) (neg2 b158) b168 b7
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b163 : ¬ v 163 := u6x0 (d9738 v h) b19 (neg2 b199) (neg2 b235) b17 b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b35 : v 35 := u7x0 (d9739 v h) b225 (neg2 b199) (neg2 b158) (neg2 b235) b5 (neg2 b2)
  have b50 : v 50 := u6x0 (d9740 v h) b41 b49 b7 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u7x0 (d9741 v h) (neg2 b50) b163 (neg2 b57) (neg2 b18) (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b20 : ¬ v 20 := u16x0 (d9439 v h) (neg2 b240) (neg2 b50) (neg2 b172) b189 (neg2 b199) b225 b365 b337 b309 (neg2 b18) b7 (neg2 b235) b49 b5 (neg2 b2)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b61 : v 61 := u5x4 h.g41.c5352 b29 b132 (neg2 b172) b204
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d9743 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 240 ∨ v 49 ∨ ¬ v 199 ∨ ¬ v 158 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 18 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b19 : v 19 := u6x1 (d9738 v h) (neg2 b163) (neg2 b199) (neg2 b235) b17 b5
  have b52 : ¬ v 52 := u4x3 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  exact u8x8 (d9032 v h) (neg2 b158) (neg2 b240) b52 b379 b351 b323 b50 b295

theorem d9744 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 49 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b41 : v 41 := u5x0 (d9742 v h) b49 b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b240 : v 240 := u7x0 (d9696 v h) b42 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b57 : v 57 := u12x0 (d9674 v h) b42 (neg2 b41) b49 (neg2 b27) (neg2 b199) (neg2 b262) b168 (neg2 b235) b17 b5 (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b35 : v 35 := u5x1 h.g36.c4686 b5 b43 (neg2 b199) (neg2 b235)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u9x1 (d9476 v h) b153 b58 b33 (neg2 b35) (neg2 b27) (neg2 b240) b7 (neg2 b158)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u8x2 (d9032 v h) (neg2 b158) (neg2 b240) b379 b351 b323 b50 b295
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9745 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b41 : v 41 := u5x0 (d9742 v h) b49 b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b240 : v 240 := u7x0 (d9696 v h) b42 b49 b168 b7 (neg2 b2) (neg2 b1)
  have b57 : v 57 := u12x0 (d9674 v h) b42 (neg2 b41) b49 (neg2 b27) (neg2 b199) (neg2 b262) b168 (neg2 b235) b17 b5 (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b35 : v 35 := u5x1 h.g36.c4686 b5 b43 (neg2 b199) (neg2 b235)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b225 : ¬ v 225 := u4x3 (d8027 v h) b168 b25 b49
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u9x1 (d9476 v h) b153 b58 b33 (neg2 b35) (neg2 b27) (neg2 b240) b7 (neg2 b158)
  have b163 : ¬ v 163 := u11x0 (d9743 v h) (neg2 b36) (neg2 b35) (neg2 b240) b49 (neg2 b199) (neg2 b158) (neg2 b235) b17 (neg2 b18) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b50 : v 50 := u5x0 (d9744 v h) b49 b7 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u7x0 (d9741 v h) (neg2 b50) b163 (neg2 b57) (neg2 b18) (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b20 : ¬ v 20 := u16x0 (d9439 v h) (neg2 b240) (neg2 b50) (neg2 b172) b189 (neg2 b199) b225 b365 b337 b309 (neg2 b18) b7 (neg2 b235) b49 b5 (neg2 b2)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  exact u5x5 h.g41.c5343 b29 b132 b168 b204 b61

theorem d9746 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 41 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b274 : v 274 := u8x3 (d9397 v h) b7 b240 b276 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b25 : ¬ v 25 := u6x0 (d9689 v h) b240 (neg2 b49) b7 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g35.c4534 b132 b168 b50 b240
  have b19 : ¬ v 19 := u8x2 (d9428 v h) (neg2 b26) b272 (neg2 b199) (neg2 b18) b270 (neg2 b2) (neg2 b1)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b163 : ¬ v 163 := u3x1 h.g46.c6540 (neg2 b274) b5
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b3 : ¬ v 3 := u4x0 h.g3.c312 (neg2 b10) (neg2 b49) (neg2 b53)
  have b8 : ¬ v 8 := u4x0 h.g2.c215 (neg2 b10) (neg2 b20) (neg2 b21)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b225 : v 225 := u7x0 (d9533 v h) b9 (neg2 b21) b189 b153 (neg2 b20) b7
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d9747 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 50 ∨ ¬ v 27 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u5x1 h.g36.c4677 b5 (neg2 b163) (neg2 b199) (neg2 b235)
  have b19 : v 19 := u6x1 (d9738 v h) (neg2 b163) (neg2 b199) (neg2 b235) b17 b5
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  exact u5x5 h.g36.c4590 b26 b34 b168 b50 b58

theorem d9748 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 204 ∨ v 19 ∨ ¬ v 58 ∨ ¬ v 35 ∨ v 189 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 235 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 18 ∨ v 132 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b21 : ¬ v 21 := u11x0 (d9366 v h) (neg2 b35) (neg2 b58) b204 (neg2 b27) b132 (neg2 b172) b189 (neg2 b18) b168 (neg2 b2)
  exact u9x9 (d9359 v h) b21 b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5

theorem d9749 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 58 ∨ v 57 ∨ ¬ v 35 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b172 : ¬ v 172 := u16x0 (d9748 v h) b204 b19 (neg2 b58) (neg2 b35) b189 (neg2 b199) b168 (neg2 b235) b365 b337 b309 (neg2 b18) b132 b5 (neg2 b2)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u8x8 (d9613 v h) (neg2 b25) b53 (neg2 b9) b204 b168 b132 (neg2 b2) (neg2 b1)

end Cached8101.EightSquare
