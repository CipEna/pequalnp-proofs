import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup17

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13389 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 3 ∨ v 12 ∨ ¬ v 71 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d13390 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ v 3 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d13392 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 5 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d13393 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 5 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d13394 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 37 ∨ ¬ v 34 ∨ v 189 ∨ v 283 ∨ ¬ v 73 ∨ v 9 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b225 : v 225 := u5x4 h.g39.c5152 b9 b37 b153 b189
  have b244 : ¬ v 244 := u5x4 h.g39.c5153 b9 b37 b153 b189
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b282 : v 282 := u5x2 h.g47.c6627 (neg2 b73) b281 b283 b284
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b172 : v 172 := u2x1 h.g46.c6603 (neg2 b282)
  have b18 : v 18 := u3x2 h.g46.c6605 (neg2 b282) (neg2 b158)
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b373 : ¬ v 373 := u3x0 h.g55.c7362 (neg2 b172) b37
  have b345 : ¬ v 345 := u3x0 h.g52.c7130 (neg2 b172) b37
  have b317 : ¬ v 317 := u3x0 h.g49.c6898 (neg2 b172) b37
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d13395 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 71 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  exact u9x9 (d13388 v h) (neg2 b3) b12 (neg2 b73) (neg2 b5) (neg2 b71) b58 (neg2 b61) (neg2 b11) (neg2 b1)

theorem d13396 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b37 : v 37 := u8x1 (d13394 v h) b153 (neg2 b34) b189 b283 (neg2 b73) b9 b2
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b39 : ¬ v 39 := u4x1 h.g8.c696 (neg2 b37) (neg2 b61) (neg2 b63)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u8x8 (d13188 v h) b189 b39 b180 b13 b14 b306 b3 (neg2 b70)

theorem d13397 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 13 ∨ ¬ v 57 ∨ v 214 ∨ v 178 ∨ ¬ v 63 ∨ v 115 ∨ v 114 ∨ v 250 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x0 h.g8.c676 (neg2 b37) (neg2 b57) (neg2 b61)
  have b39 : ¬ v 39 := u4x1 h.g8.c696 (neg2 b37) (neg2 b61) (neg2 b63)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d13398 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 37 ∨ ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  exact u5x5 h.g16.c1998 b35 b37 b38 b75 b40

theorem d13399 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b3 : ¬ v 3 := u8x0 (d13395 v h) (neg2 b73) (neg2 b5) (neg2 b71) b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b57 : v 57 := u9x0 (d13396 v h) (neg2 b63) (neg2 b10) b3 (neg2 b73) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b21 : ¬ v 21 := u4x1 h.g5.c480 (neg2 b17) (neg2 b57) (neg2 b61)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b18 : v 18 := u5x0 h.g13.c1433 b21 b22 b23 b72
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b37 : ¬ v 37 := u10x0 (d13397 v h) b13 (neg2 b57) b214 b178 (neg2 b63) b115 b114 b250 (neg2 b61)
  have b33 : ¬ v 33 := u7x0 (d13398 v h) b37 (neg2 b15) (neg2 b5) (neg2 b11) b75 (neg2 b1)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b110 : v 110 := u4x3 (d12032 v h) b7 (neg2 b67) b112
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  exact u4x4 h.g2.c205 (neg2 b4) (neg2 b8) (neg2 b18) (neg2 b20)

theorem d13400 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 72 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b73 : ¬ v 73 := u7x0 (d13399 v h) (neg2 b5) b72 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b96 : ¬ v 96 := u5x4 h.g21.c2918 b59 b73 b62 b75
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d13401 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 73 ∨ v 72 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u6x0 (d13400 v h) b72 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b96 : ¬ v 96 := u5x4 h.g21.c2918 b59 b73 b62 b75
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d13402 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d13403 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 62 ∨ ¬ v 3 ∨ v 73 ∨ ¬ v 71 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b64 : v 64 := u5x4 h.g21.c2919 b59 b73 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  exact u9x9 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b16 b253

theorem d13404 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 41 ∨ ¬ v 59 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 5 ∨ v 68 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b35 : v 35 := u5x1 h.g36.c4685 b5 b43 (neg2 b199) b225
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13405 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 3 ∨ v 73 ∨ v 5 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b59 : v 59 := u8x0 (d13403 v h) b62 (neg2 b3) b73 (neg2 b71) b58 b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b67 : v 67 := u9x0 (d13404 v h) b41 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b43 : v 43 := u7x2 (d13198 v h) (neg2 b67) b160 b155 b196 b5 (neg2 b1)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b230 : v 230 := u7x3 (d13370 v h) b57 (neg2 b43) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  exact u2x2 h.g31.c3946 (neg2 b229) b96

theorem d13406 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 72 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u6x0 (d13400 v h) b72 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b3 : v 3 := u7x0 (d13401 v h) b73 b72 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b10 : ¬ v 10 := u6x0 (d13402 v h) (neg2 b3) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b62 : v 62 := u8x0 (d13405 v h) (neg2 b3) b73 b5 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61) (neg2 b62)

theorem d13407 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 73 ∨ v 155 ∨ ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 71 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b10 : ¬ v 10 := u6x0 (d13402 v h) (neg2 b3) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b281 : v 281 := u5x1 h.g47.c6627 (neg2 b73) b282 b283 b284
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b140 : ¬ v 140 := u3x1 h.g46.c6600 (neg2 b281) b22
  exact u2x2 h.g49.c6827 (neg2 b309) b140

theorem d13408 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d13400 v h) b72 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b73 : v 73 := u6x0 (d13406 v h) b72 (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b3 : ¬ v 3 := u10x0 (d13407 v h) (neg2 b73) b155 (neg2 b74) (neg2 b6) (neg2 b71) b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  exact u3x3 h.g51.c7043 (neg2 b335) (neg2 b189) b3

theorem d13409 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 187 ∨ v 188 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 12 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  have b186 : ¬ v 186 := u2x1 (d12927 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b53 : v 53 := u5x3 h.g40.c5159 b9 b37 b153 (neg2 b244)
  have b185 : v 185 := u5x1 h.g28.c3689 (neg2 b189) b186 b187 b188
  have b49 : ¬ v 49 := u4x0 h.g9.c760 (neg2 b53) (neg2 b57) (neg2 b61)
  have b89 : v 89 := u2x1 h.g28.c3657 (neg2 b185)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d13410 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 71 ∨ v 68 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b113 : v 113 := u8x5 (d13384 v h) (neg2 b72) (neg2 b71) b209 b137 b245 (neg2 b11) (neg2 b1)
  have b12 : v 12 := u7x0 (d13383 v h) (neg2 b72) (neg2 b71) b209 b137 b245 b261
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b6 : ¬ v 6 := u10x0 (d13409 v h) b187 b188 (neg2 b10) (neg2 b33) (neg2 b12) b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  exact u4x4 (d12396 v h) (neg2 b113) b197 b196 b198

theorem d13411 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : v 72 := u5x0 (d13408 v h) (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b73 : ¬ v 73 := u8x0 (d13410 v h) (neg2 b72) (neg2 b71) b68 b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b6 : v 6 := u5x0 h.g10.c1124 b73 (neg2 b70) (neg2 b71) (neg2 b72)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2919 b59 b73 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c361 (neg2 b10) (neg2 b61) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  exact u9x9 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b16 b253

theorem d13412 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : v 72 := u5x0 (d13408 v h) (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b10 : ¬ v 10 := u5x0 (d13411 v h) (neg2 b71) (neg2 b11) b75 (neg2 b1)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13413 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 244 ∨ v 207 ∨ ¬ v 6 ∨ v 10 ∨ v 68 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b208 : v 208 := u4x2 h.g39.c5097 b136 b172 b244
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b67 : ¬ v 67 := u3x1 h.g29.c3798 (neg2 b206) b9
  exact u5x5 h.g10.c1102 b3 b10 b12 b67 b68

theorem d13414 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 155 ∨ ¬ v 34 ∨ v 354 ∨ v 93 ∨ ¬ v 134 ∨ ¬ v 9 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : v 134 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b91 : v 91 := u2x1 h.g29.c3797 (neg2 b206)
  have b37 : v 37 := u3x2 h.g29.c3802 (neg2 b206) (neg2 b83)
  have b53 : v 53 := u3x2 h.g24.c3339 (neg2 b134) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  exact u8x8 (d9858 v h) b58 b93 b355 b354 b155 b50 b49 b2

theorem d13415 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 113 ∨ ¬ v 83 ∨ ¬ v 9 ∨ v 284 ∨ ¬ v 72 ∨ v 282 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u5x1 (d13393 v h) (neg2 b9) b58 (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b38 : ¬ v 38 := u4x3 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b37)
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b73 : v 73 := u5x1 h.g16.c1942 b35 b38 b75 b76
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b281 : v 281 := u5x1 h.g47.c6627 (neg2 b73) b282 b283 b284
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b140 : ¬ v 140 := u3x1 h.g46.c6600 (neg2 b281) b22
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3605 (neg2 b96) b62
  have b211 : ¬ v 211 := u3x0 h.g30.c3837 (neg2 b96) b62
  have b69 : v 69 := u5x1 h.g20.c2837 b58 b62 b71 (neg2 b96)
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  exact u3x3 h.g32.c4064 (neg2 b247) (neg2 b72) b12

theorem d13416 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 17 ∨ v 38 ∨ v 37 ∨ ¬ v 83 ∨ v 5 ∨ v 57 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u5x4 h.g16.c1996 b35 b37 b38 b75
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  exact u8x8 (d11698 v h) b5 b197 b161 (neg2 b74) b17 b35 b57 (neg2 b76)

theorem d13417 (v : Nat → Prop) (h : Inputs v) : v 244 ∨ ¬ v 72 ∨ v 10 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : ¬ v 244 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u5x0 h.g11.c1175 b10 (neg2 b70) b75 (neg2 b72)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b291 : ¬ v 291 := u2x0 h.g47.c6677 b244
  have b136 : v 136 := u10x0 (d13413 v h) b244 b207 (neg2 b6) b10 b68 b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b5 : ¬ v 5 := u5x1 (d13393 v h) (neg2 b9) b58 (neg2 b61) (neg2 b1)
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b206 : ¬ v 206 := u9x0 (d13414 v h) b155 (neg2 b34) b354 b93 (neg2 b134) (neg2 b9) b58 (neg2 b1)
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b37 : ¬ v 37 := u10x0 (d13415 v h) b113 (neg2 b83) (neg2 b9) b284 (neg2 b72) b282 (neg2 b11) b75 (neg2 b1)
  have b33 : v 33 := u5x0 h.g15.c1819 b37 b66 (neg2 b83) b68
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b35 : v 35 := u8x0 (d13416 v h) b17 b38 b37 (neg2 b83) b5 b57 b75
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  exact u5x5 (d13264 v h) (neg2 b72) b4 b10 b3 b2

theorem d13418 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 244 ∨ ¬ v 6 ∨ v 10 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b3 : v 3 := u5x1 (d13376 v h) b57 b41 b58 (neg2 b158)
  exact u6x6 (d11087 v h) (neg2 b1) b43 b41 b35 (neg2 b6) (neg2 b3)

theorem d13419 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 230 ∨ ¬ v 3 ∨ v 67 ∨ ¬ v 6 ∨ v 68 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b41 : v 41 := u9x1 (d13404 v h) b67 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d13420 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 10 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u5x0 h.g11.c1175 b10 (neg2 b70) b75 (neg2 b72)
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b244 : v 244 := u6x0 (d13417 v h) (neg2 b72) b10 (neg2 b11) b75 (neg2 b1)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b9 : ¬ v 9 := u8x0 (d13418 v h) (neg2 b4) (neg2 b244) (neg2 b6) b10 b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : v 57 := u10x0 (d13419 v h) b230 (neg2 b3) b67 (neg2 b6) b68 b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b76 : v 76 := u5x4 h.g21.c2920 b59 b73 b62 (neg2 b95)
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13421 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 308 ∨ v 155 ∨ v 356 ∨ ¬ v 69 ∨ v 62 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b140 : ¬ v 140 := u3x1 h.g53.c7206 (neg2 b354) b62
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b143 : v 143 := u4x3 h.g25.c3399 (neg2 b144) b141 b142
  have b46 : v 46 := u5x2 h.g41.c5527 b12 b122 (neg2 b212) b62
  have b47 : v 47 := u3x2 h.g25.c3396 (neg2 b143) (neg2 b88)
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d13422 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 57 ∨ v 273 ∨ v 10 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b72 : ¬ v 72 := u5x0 (d13420 v h) b10 (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b93 : ¬ v 93 := u5x1 h.g20.c2863 b58 b62 b71 b72
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b95 : ¬ v 95 := u9x0 (d13421 v h) b308 b155 b356 (neg2 b69) b62 b58 (neg2 b11) (neg2 b1)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b73 : v 73 := u5x1 h.g21.c2918 b59 b62 b75 (neg2 b96)
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b140 : ¬ v 140 := u3x1 h.g56.c7438 (neg2 b382) b62
  have b21 : ¬ v 21 := u4x1 h.g5.c480 (neg2 b17) (neg2 b57) (neg2 b61)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d13423 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 273 ∨ v 10 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u5x0 (d13420 v h) b10 (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b6 : ¬ v 6 := u7x0 (d13422 v h) (neg2 b57) b273 b10 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d13424 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 72 ∨ v 71 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u3x2 h.g22.c3129 (neg2 b105) (neg2 b69)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13425 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 57 ∨ v 273 ∨ v 155 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 72 ∨ v 71 ∨ v 68 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b67 : v 67 := u9x0 (d13404 v h) b41 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b43 : v 43 := u7x2 (d13198 v h) (neg2 b67) b160 b155 b196 b5 (neg2 b1)
  exact u7x7 (d13370 v h) b57 (neg2 b43) (neg2 b6) b230 b58 (neg2 b61) (neg2 b1)

theorem d13426 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ v 10 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b72 : ¬ v 72 := u5x0 (d13420 v h) b10 (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u6x0 (d13424 v h) b72 b71 b58 (neg2 b11) (neg2 b1)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u6x0 (d13423 v h) b273 b10 (neg2 b11) b75 (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b62 : v 62 := u14x0 (d13425 v h) b57 b273 b155 b196 (neg2 b6) (neg2 b74) b72 b71 b68 b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 h.g2.c184 (neg2 b11) (neg2 b59) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c352 (neg2 b6) (neg2 b59) (neg2 b62)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61) (neg2 b62)

theorem d13427 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : ¬ v 72 := u5x0 (d13420 v h) b10 (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u6x0 (d13424 v h) b72 b71 b58 (neg2 b11) (neg2 b1)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b273 : v 273 := u5x0 (d13426 v h) b10 (neg2 b11) b75 (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b5 : ¬ v 5 := u5x1 (d13393 v h) (neg2 b9) b58 (neg2 b61) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b69 : v 69 := u5x1 h.g20.c2836 b58 b62 b71 b72
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b67 : v 67 := u9x0 (d13404 v h) b41 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)
  have b230 : v 230 := u5x4 h.g40.c5224 b10 (neg2 b136) b45 b194
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  exact u3x3 h.g26.c3489 (neg2 b157) (neg2 b96) b58

theorem d13428 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 4 ∨ v 9 ∨ v 153 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b53 : v 53 := u5x3 h.g40.c5159 b9 b37 b153 (neg2 b244)
  have b50 : v 50 := u5x3 h.g34.c4428 b2 b34 b153 b58
  exact u4x4 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50) (neg2 b53)

theorem d13429 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 62 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u4x0 (d13427 v h) (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u6x1 (d13402 v h) (neg2 b10) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b64 : v 64 := u5x4 h.g20.c2838 b58 b69 b62 b71
  have b96 : ¬ v 96 := u5x4 h.g20.c2837 b58 b69 b62 b71
  have b72 : v 72 := u5x4 h.g20.c2836 b58 b69 b62 b71
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b5 : v 5 := u9x0 (d13428 v h) (neg2 b4) b9 b153 b59 (neg2 b6) (neg2 b10) b58 (neg2 b1)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  exact u5x5 h.g16.c1971 b35 (neg2 b81) b38 b75 b40

theorem d13430 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : v 10 := u4x0 (d13427 v h) (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u4x0 (d13412 v h) (neg2 b11) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13387 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d13429 v h) b62 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b72 : v 72 := u6x1 (d13424 v h) (neg2 b105) b71 b58 (neg2 b11) (neg2 b1)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b64 : v 64 := u5x4 h.g20.c2838 b58 b69 b62 b71
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b125 : ¬ v 125 := u7x0 (d13213 v h) (neg2 b197) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b53 : v 53 := u5x1 h.g19.c2469 b49 b66 (neg2 b91) b68
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b12 : ¬ v 12 := u4x1 h.g4.c331 (neg2 b10) (neg2 b53) (neg2 b54)
  have b56 : ¬ v 56 := u4x1 h.g9.c781 (neg2 b53) (neg2 b61) (neg2 b64)
  have b18 : v 18 := u15x0 (d13222 v h) (neg2 b10) (neg2 b72) b235 b71 (neg2 b197) b127 b22 b62 b69 (neg2 b5) b163 (neg2 b11) b75 b2
  have b24 : v 24 := u5x0 h.g44.c6241 b127 b163 b56 b235
  have b57 : ¬ v 57 := u4x2 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b64)
  have b21 : ¬ v 21 := u4x0 h.g6.c501 (neg2 b24) (neg2 b61) (neg2 b64)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b41 : v 41 := u10x4 (d13301 v h) b49 b57 (neg2 b17) b69 b71 b21 (neg2 b18) (neg2 b11) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d13431 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b10 : v 10 := u4x0 (d13427 v h) (neg2 b11) b75 (neg2 b1)
  have b62 : v 62 := u4x0 (d13430 v h) (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b5 : ¬ v 5 := u5x1 (d13392 v h) (neg2 b62) b58 (neg2 b11) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  exact u3x3 h.g22.c3137 (neg2 b106) (neg2 b70) b6

theorem d13432 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 281 ∨ v 273 ∨ ¬ v 61 ∨ ¬ v 34 ∨ v 194 ∨ ¬ v 59 ∨ v 283 ∨ ¬ v 73 ∨ v 6 ∨ ¬ v 10 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b12 : ¬ v 12 := u4x1 h.g4.c359 (neg2 b10) (neg2 b61) (neg2 b62)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b46 : v 46 := u5x2 h.g41.c5523 b12 b122 b194 (neg2 b248)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b43 : ¬ v 43 := u4x0 h.g8.c744 (neg2 b46) (neg2 b59) (neg2 b62)
  have b45 : ¬ v 45 := u4x0 h.g8.c751 (neg2 b46) (neg2 b61) (neg2 b62)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b4 : v 4 := u6x3 (d10002 v h) (neg2 b230) b11 b305 b273 b2
  have b18 : v 18 := u6x0 (d13258 v h) b281 (neg2 b230) b283 (neg2 b73) (neg2 b158)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  exact u5x5 h.g41.c5335 b21 b37 b45 (neg2 b208) b235

theorem d13433 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 208 ∨ v 235 ∨ ¬ v 248 ∨ v 12 ∨ ¬ v 34 ∨ v 335 ∨ v 363 ∨ v 6 ∨ ¬ v 10 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b127 : v 127 := u5x1 h.g40.c5263 b21 b163 (neg2 b208) b235
  have b37 : v 37 := u5x1 h.g40.c5317 b21 b163 (neg2 b208) b235
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  exact u10x10 (d9934 v h) b12 b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2

theorem d13434 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 62 ∨ ¬ v 61 ∨ v 57 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b63 : ¬ v 63 := u9x1 (d13396 v h) b57 (neg2 b10) b3 (neg2 b73) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b37 : v 37 := u8x1 (d13394 v h) b153 (neg2 b34) b189 b283 (neg2 b73) b9 b2
  have b72 : v 72 := u5x4 h.g20.c2842 b58 b69 b62 b63
  have b96 : ¬ v 96 := u5x4 h.g20.c2843 b58 b69 b62 b63
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  exact u5x5 (d13143 v h) b58 b93 b96 (neg2 b156) b101

theorem d13435 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 21 ∨ ¬ v 3 ∨ v 62 ∨ v 273 ∨ ¬ v 61 ∨ ¬ v 34 ∨ v 189 ∨ ¬ v 59 ∨ v 123 ∨ v 6 ∨ ¬ v 10 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u5x1 h.g41.c5335 b21 b45 (neg2 b208) b235
  have b127 : v 127 := u5x1 h.g40.c5281 b21 b45 (neg2 b208) b235
  have b12 : v 12 := u12x4 (d13433 v h) b21 (neg2 b208) b235 (neg2 b248) (neg2 b34) b335 b363 b6 (neg2 b10) b11 b2
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b153 : v 153 := u5x2 h.g41.c5479 b11 b38 b189 b62
  have b347 : ¬ v 347 := u3x0 h.g52.c7147 (neg2 b248) b38
  have b375 : ¬ v 375 := u3x0 h.g55.c7379 (neg2 b248) b38
  have b373 : ¬ v 373 := u3x0 h.g55.c7358 (neg2 b153) b33
  have b345 : ¬ v 345 := u3x0 h.g52.c7126 (neg2 b153) b33
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d13436 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 57 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b62 : ¬ v 62 := u13x0 (d13432 v h) b281 b273 (neg2 b61) (neg2 b34) b194 (neg2 b59) b283 (neg2 b73) b6 (neg2 b10) b11 (neg2 b1)
  have b3 : v 3 := u10x0 (d13434 v h) b62 (neg2 b61) b57 b69 (neg2 b73) (neg2 b5) (neg2 b10) b58 (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b4 : v 4 := u14x0 (d13435 v h) b21 (neg2 b3) b62 b273 (neg2 b61) (neg2 b34) b189 (neg2 b59) b123 b6 (neg2 b10) b11 (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b230 : ¬ v 230 := u6x2 (d13258 v h) b18 b281 b283 (neg2 b73) (neg2 b158)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b244 : v 244 := u2x1 h.g47.c6619 (neg2 b284)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5171 b9 b37 b45 b189 (neg2 b244)

theorem d13437 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 34 ∨ v 189 ∨ v 11 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b38 : v 38 := u5x1 h.g41.c5488 b11 (neg2 b176) b189 b62
  exact u4x4 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d13438 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 50 ∨ ¬ v 53 ∨ v 57 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b10)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b41 : v 41 := u5x2 (d13376 v h) b57 b3 b58 (neg2 b158)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d13439 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 21 ∨ v 61 ∨ v 57 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b53 : v 53 := u5x3 h.g41.c5322 b21 b37 b163 b61
  have b50 : ¬ v 50 := u4x2 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b53)
  have b9 : ¬ v 9 := u9x0 (d13438 v h) b50 (neg2 b53) b57 (neg2 b5) b6 (neg2 b10) b58 (neg2 b1)
  have b45 : v 45 := u5x2 h.g40.c5172 b9 b37 b189 b61
  have b153 : v 153 := u5x2 h.g39.c5154 b9 b37 b189 b61
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b49 : ¬ v 49 := u4x2 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b53)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  exact u8x8 (d9858 v h) b58 b93 b355 b354 b155 b50 b49 b2

theorem d13440 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 275 ∨ v 57 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b3 : v 3 := u5x1 (d13376 v h) b57 b41 b58 (neg2 b158)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d13441 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b61 : ¬ v 61 := u10x0 (d13436 v h) b57 b69 (neg2 b73) (neg2 b5) b6 (neg2 b10) b58 b11 (neg2 b1)
  have b208 : ¬ v 208 := u5x3 (d9842 v h) b61 b57 b58 (neg2 b158)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b4 : v 4 := u9x0 (d13440 v h) b275 b57 (neg2 b5) b6 (neg2 b10) b58 b11 (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b21 : v 21 := u9x1 (d13439 v h) (neg2 b4) b61 b57 (neg2 b5) b6 (neg2 b10) b58 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b17) (neg2 b21)
  have b153 : v 153 := u5x2 h.g39.c5154 b9 b37 b189 b61
  exact u2x2 (d12924 v h) b3 (neg2 b153)

theorem d13442 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 4 ∨ v 41 ∨ v 127 ∨ v 283 ∨ ¬ v 73 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b17) (neg2 b21)
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b194 : ¬ v 194 := u5x3 h.g35.c4461 b18 b127 (neg2 b158) b58
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b230 : v 230 := u5x4 h.g33.c4140 b3 b122 b41 b194
  exact u6x6 (d13258 v h) b18 b281 (neg2 b230) b283 (neg2 b73) (neg2 b158)

theorem d13443 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 3 ∨ v 275 ∨ ¬ v 4 ∨ v 41 ∨ v 283 ∨ ¬ v 73 ∨ ¬ v 10 ∨ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b37 : v 37 := u8x1 (d13394 v h) b153 (neg2 b34) b189 b283 (neg2 b73) b9 b2
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d13444 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 4 ∨ v 41 ∨ v 127 ∨ ¬ v 57 ∨ v 283 ∨ ¬ v 73 ∨ v 163 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b21 : ¬ v 21 := u9x0 (d13442 v h) (neg2 b4) b41 b127 b283 (neg2 b73) (neg2 b10) b58 (neg2 b1)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b9 : v 9 := u10x0 (d13443 v h) b3 b275 (neg2 b4) b41 b283 (neg2 b73) (neg2 b10) b58 b2
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b53 : v 53 := u5x3 h.g40.c5268 b21 b127 b163 b61
  have b50 : ¬ v 50 := u4x2 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  exact u4x4 (d7990 v h) b230 b3 b49 b41

theorem d13445 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 41 ∨ v 127 ∨ ¬ v 57 ∨ v 283 ∨ ¬ v 73 ∨ v 163 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b21 : ¬ v 21 := u9x0 (d13442 v h) (neg2 b4) b41 b127 b283 (neg2 b73) (neg2 b10) b58 (neg2 b1)
  have b3 : v 3 := u11x0 (d13444 v h) (neg2 b4) b41 b127 (neg2 b57) b283 (neg2 b73) b163 (neg2 b10) b58 (neg2 b1)
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b53 : v 53 := u5x3 h.g40.c5268 b21 b127 b163 b61
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  exact u4x4 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50) (neg2 b53)

theorem d13446 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 276 ∨ v 127 ∨ ¬ v 57 ∨ ¬ v 17 ∨ v 163 ∨ ¬ v 10 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b208 : ¬ v 208 := u5x3 h.g40.c5265 b21 b127 b163 b61
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13447 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b57 : v 57 := u9x0 (d13441 v h) b69 (neg2 b73) (neg2 b5) b6 (neg2 b10) b58 b11 (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b4 : ¬ v 4 := u10x0 (d13445 v h) b41 b127 (neg2 b57) b283 (neg2 b73) b163 (neg2 b10) b58 (neg2 b1)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b3 : ¬ v 3 := u8x0 (d13446 v h) b276 b127 (neg2 b57) (neg2 b17) b163 (neg2 b10) (neg2 b1)
  have b273 : v 273 := u6x2 (d10281 v h) b4 b11 b41 b3 b2
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u5x5 h.g40.c5268 b21 b127 b163 b53 b61

theorem d13448 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 267 ∨ ¬ v 53 ∨ v 127 ∨ ¬ v 57 ∨ v 283 ∨ ¬ v 73 ∨ v 3 ∨ v 9 ∨ v 58 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b37 : v 37 := u8x1 (d13394 v h) b153 (neg2 b34) b189 b283 (neg2 b73) b9 b2
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b38 : v 38 := u5x1 h.g41.c5479 b11 b153 b189 b62
  have b18 : v 18 := u5x0 h.g35.c4464 b127 (neg2 b158) b50 b58
  exact u4x4 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34) (neg2 b38)

theorem d13449 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 61 ∨ v 127 ∨ ¬ v 57 ∨ v 21 ∨ v 283 ∨ v 19 ∨ ¬ v 73 ∨ v 3 ∨ v 9 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b208 : ¬ v 208 := u5x3 h.g40.c5265 b21 b127 b163 b61
  have b53 : v 53 := u5x3 h.g40.c5268 b21 b127 b163 b61
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b307 : ¬ v 307 := u12x0 (d13448 v h) (neg2 b267) (neg2 b53) b127 (neg2 b57) b283 (neg2 b73) b3 b9 b58 b11 b2
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b50 : ¬ v 50 := u4x2 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b53)
  have b34 : v 34 := u5x1 h.g35.c4437 b2 (neg2 b158) b50 b58
  have b18 : v 18 := u5x0 h.g35.c4464 b127 (neg2 b158) b50 b58
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b235 : v 235 := u5x4 h.g42.c5654 b22 b38 (neg2 b176) b54
  have b282 : ¬ v 282 := u3x0 h.g46.c6608 (neg2 b176) b22
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d13450 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 59 ∨ v 21 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b163 : v 163 := u14x0 (d13449 v h) b61 b127 (neg2 b57) b21 b283 b19 (neg2 b73) b3 b9 (neg2 b10) b58 b11 b2
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b244 : v 244 := u2x1 h.g47.c6619 (neg2 b284)
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : v 76 := u5x4 h.g21.c2953 b59 b61 b74 b75
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b365 : v 365 := u5x1 h.g54.c7323 (neg2 b76) b366 b367 b368
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : v 148 := u2x1 h.g54.c7291 (neg2 b365)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13451 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 61 ∨ v 253 ∨ ¬ v 57 ∨ ¬ v 73 ∨ v 9 ∨ ¬ v 10 ∨ v 254 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u4x1 h.g4.c361 (neg2 b10) (neg2 b61) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b71 : v 71 := u5x3 h.g9.c860 b2 b9 b11 b15
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d13452 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 284 ∨ v 64 ∨ ¬ v 61 ∨ ¬ v 57 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b284 : v 284 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b71 : v 71 := u5x3 h.g9.c860 b2 b9 b11 b15
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b62 : v 62 := u5x2 h.g20.c2844 b58 b69 b63 b64
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b252 : ¬ v 252 := u3x1 h.g47.c6625 (neg2 b284) b23
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c359 (neg2 b10) (neg2 b61) (neg2 b62)
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b248 : ¬ v 248 := u3x1 h.g47.c6624 (neg2 b284) b22
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  exact u3x3 h.g51.c7048 (neg2 b335) (neg2 b212) b12

theorem d13453 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 145 ∨ v 217 ∨ v 16 ∨ v 253 ∨ v 254 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b148 : v 148 := u7x4 (d13093 v h) b16 b254 b253 b217 (neg2 b71) b2
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  exact u4x4 h.g25.c3424 (neg2 b148) b145 b146 b147

theorem d13454 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 61 ∨ v 253 ∨ ¬ v 57 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b284 : v 284 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b64 : ¬ v 64 := u10x0 (d13451 v h) (neg2 b61) b253 (neg2 b57) (neg2 b73) b9 (neg2 b10) b254 b11 (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b15 : v 15 := u12x0 (d13452 v h) (neg2 b284) b64 (neg2 b61) (neg2 b57) (neg2 b17) (neg2 b5) (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  have b256 : ¬ v 256 := u3x1 h.g47.c6626 (neg2 b284) b24
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b71 : ¬ v 71 := u7x0 (d13453 v h) b145 b217 b16 b253 b254 b2
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b62 : v 62 := u5x2 h.g20.c2838 b58 b69 b71 b64
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c359 (neg2 b10) (neg2 b61) (neg2 b62)
  have b212 : ¬ v 212 := u3x1 h.g54.c7280 (neg2 b363) b12
  have b248 : ¬ v 248 := u3x1 h.g47.c6624 (neg2 b284) b22
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d13455 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 21 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b61 : v 61 := u9x0 (d13450 v h) b59 b21 (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b284 : ¬ v 284 := u11x0 (d13454 v h) (neg2 b61) b253 (neg2 b57) (neg2 b73) (neg2 b5) (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b282 : v 282 := u5x2 h.g47.c6627 (neg2 b73) b281 b283 b284
  have b172 : v 172 := u2x1 h.g46.c6603 (neg2 b282)
  have b18 : v 18 := u3x2 h.g46.c6605 (neg2 b282) (neg2 b158)
  have b163 : ¬ v 163 := u3x1 h.g46.c6606 (neg2 b282) b19
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b53 : v 53 := u5x3 h.g40.c5267 b21 b127 b163 (neg2 b244)
  have b307 : ¬ v 307 := u12x0 (d13448 v h) (neg2 b267) (neg2 b53) b127 (neg2 b57) b283 (neg2 b73) b3 b9 b58 b11 b2
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b22 : v 22 := u3x2 h.g46.c6608 (neg2 b282) (neg2 b176)
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d13456 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 18 ∨ v 230 ∨ ¬ v 34 ∨ ¬ v 41 ∨ v 189 ∨ v 194 ∨ ¬ v 59 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 11 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b62 : v 62 := u5x4 h.g41.c5497 b11 b38 b46 b189
  exact u4x4 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59) (neg2 b62)

theorem d13457 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 312 ∨ v 368 ∨ ¬ v 212 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 230 ∨ v 293 ∨ v 43 ∨ ¬ v 37 ∨ ¬ v 34 ∨ ¬ v 41 ∨ v 189 ∨ v 194 ∨ ¬ v 59 ∨ v 21 ∨ v 367 ∨ v 311 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 11 ∨ v 75 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b282 : v 282 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : v 172 := u2x1 h.g46.c6603 (neg2 b282)
  have b18 : v 18 := u3x2 h.g46.c6605 (neg2 b282) (neg2 b158)
  have b163 : ¬ v 163 := u3x1 h.g46.c6606 (neg2 b282) b19
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  have b366 : ¬ v 366 := u3x0 h.g54.c7304 (neg2 b172) b21
  have b310 : ¬ v 310 := u3x0 h.g49.c6840 (neg2 b172) b21
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b22 : ¬ v 22 := u12x0 (d13456 v h) (neg2 b18) b230 (neg2 b34) (neg2 b41) b189 b194 (neg2 b59) (neg2 b17) (neg2 b6) b11 b122
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b235 : ¬ v 235 := u7x0 (d9144 v h) b293 b321 b349 b377 (neg2 b127) b43
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b38 : v 38 := u5x1 h.g42.c5642 b22 b163 (neg2 b212) b235
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d13458 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 196 ∨ v 74 ∨ v 86 ∨ v 43 ∨ v 195 ∨ v 19 ∨ v 75 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b76 : v 76 := u5x4 h.g18.c2303 b43 b45 b74 b75
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13459 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 22 ∨ v 235 ∨ v 86 ∨ v 325 ∨ v 312 ∨ ¬ v 212 ∨ v 35 ∨ v 230 ∨ v 43 ∨ ¬ v 37 ∨ ¬ v 41 ∨ v 189 ∨ v 194 ∨ v 195 ∨ v 19 ∨ v 153 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b45 : v 45 := u9x0 (d13458 v h) b196 b74 b86 b43 b195 b19 b75 (neg2 b199)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b225 : v 225 := u5x4 h.g41.c5477 b11 b38 b153 b189
  have b163 : v 163 := u5x2 h.g42.c5642 b22 b38 (neg2 b212) b235
  have b33 : v 33 := u7x1 (d10157 v h) b35 b318 b346 b374 (neg2 b225) (neg2 b163)
  exact u4x4 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b41) (neg2 b45)

theorem d13460 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 37 ∨ v 189 ∨ ¬ v 59 ∨ v 153 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  exact u5x5 h.g41.c5479 b11 b38 b153 b189 b62

theorem d13461 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b59 : v 59 := u8x0 (d13455 v h) b21 (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b41 : v 41 := u5x2 (d13376 v h) b57 b3 b58 (neg2 b158)
  have b208 : ¬ v 208 := u5x3 (d9842 v h) b61 b57 b58 (neg2 b158)
  have b4 : ¬ v 4 := u7x0 (d13187 v h) (neg2 b10) (neg2 b5) (neg2 b6) (neg2 b59) b61 (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b37 : v 37 := u8x1 (d13394 v h) b153 (neg2 b34) b189 b283 (neg2 b73) b9 b2
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b293 : ¬ v 293 := u2x0 h.g47.c6694 b208
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b282 : ¬ v 282 := u26x0 (d13457 v h) b312 b368 (neg2 b212) b321 b349 b377 b230 b293 b43 (neg2 b37) (neg2 b34) (neg2 b41) b189 b194 (neg2 b59) b21 b367 b311 b19 (neg2 b17) (neg2 b6) (neg2 b10) b11 b75 b122
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b235 : ¬ v 235 := u3x1 h.g47.c6622 (neg2 b284) b19
  have b12 : ¬ v 12 := u8x0 (d13460 v h) (neg2 b37) b189 (neg2 b59) b153 (neg2 b6) (neg2 b10) b11
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b22 : v 22 := u19x1 (d13459 v h) b12 b235 b86 b325 b312 (neg2 b212) b35 b230 b43 (neg2 b37) (neg2 b41) b189 b194 b195 b19 b153 b75 (neg2 b1)
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d13462 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 86 ∨ ¬ v 37 ∨ v 312 ∨ ¬ v 41 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b21 : v 21 := u7x0 (d13461 v h) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b12 : ¬ v 12 := u8x0 (d13460 v h) (neg2 b37) b189 (neg2 b59) b153 (neg2 b6) (neg2 b10) b11
  have b208 : ¬ v 208 := u5x3 (d9842 v h) b61 b57 b58 (neg2 b158)
  have b4 : ¬ v 4 := u7x0 (d13187 v h) (neg2 b10) (neg2 b5) (neg2 b6) (neg2 b59) b61 (neg2 b1)
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b235 : ¬ v 235 := u3x1 h.g47.c6622 (neg2 b284) b19
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  exact u19x19 (d13459 v h) b12 b22 b235 b86 b325 b312 (neg2 b212) b35 b230 b43 (neg2 b37) (neg2 b41) b189 b194 b195 b19 b153 b75 (neg2 b1)

theorem d13463 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 61 ∨ v 59 ∨ ¬ v 57 ∨ v 45 ∨ v 43 ∨ ¬ v 41 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  exact u4x4 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57) (neg2 b64)

theorem d13464 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 37 ∨ v 312 ∨ ¬ v 41 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : v 21 := u7x0 (d13461 v h) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b57 : v 57 := u11x0 (d13462 v h) b86 (neg2 b37) b312 (neg2 b41) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b74 : v 74 := u8x0 (d13463 v h) b61 b59 (neg2 b57) b45 b43 (neg2 b41) b75
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b68 : ¬ v 68 := u10x1 (d12585 v h) b34 b3 b4 b155 b2 b33 (neg2 b6) b114 (neg2 b5)
  have b67 : v 67 := u5x3 h.g13.c1572 b25 b29 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  exact u4x4 (d13114 v h) b4 (neg2 b72) b156 b2

theorem d13465 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 321 ∨ v 45 ∨ ¬ v 41 ∨ v 283 ∨ ¬ v 73 ∨ v 281 ∨ v 320 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b244 : ¬ v 244 := u3x1 h.g50.c6939 (neg2 b322) b45
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d13466 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 37 ∨ v 45 ∨ v 43 ∨ ¬ v 41 ∨ v 19 ∨ ¬ v 73 ∨ v 9 ∨ ¬ v 10 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b86 : ¬ v 86 := u9x0 (d13465 v h) b321 b45 (neg2 b41) b283 (neg2 b73) b281 b320 b2
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b196 : v 196 := u9x1 (d13458 v h) b45 b74 b86 b43 b195 b19 b75 (neg2 b199)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b15 : ¬ v 15 := u4x1 h.g1.c119 (neg2 b1) (neg2 b41) (neg2 b48)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b244 : v 244 := u2x1 h.g47.c6619 (neg2 b284)
  have b71 : v 71 := u5x3 h.g9.c860 b2 b9 b11 b15
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b53 : v 53 := u5x3 h.g40.c5177 b9 b37 b45 (neg2 b244)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  exact u4x4 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50) (neg2 b53)

theorem d13467 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 306 ∨ v 37 ∨ v 3 ∨ v 9 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b208 : ¬ v 208 := u5x3 h.g39.c5156 b9 b37 b153 (neg2 b244)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13468 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 21 ∨ v 19 ∨ ¬ v 73 ∨ v 3 ∨ v 9 ∨ ¬ v 10 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b18 : v 18 := u11x0 (d13466 v h) b37 b45 b43 (neg2 b41) b19 (neg2 b73) b9 (neg2 b10) b75 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b244 : ¬ v 244 := u7x0 (d13467 v h) b306 b37 b3 b9 b11 b2
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b225 : v 225 := u5x4 h.g40.c5173 b9 b37 b45 (neg2 b208)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d13469 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 37 ∨ v 155 ∨ ¬ v 21 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b50 : v 50 := u5x3 h.g34.c4428 b2 b34 b153 b58
  have b68 : ¬ v 68 := u10x1 (d12585 v h) b34 b3 b4 b155 b2 b33 (neg2 b6) b114 (neg2 b5)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b67 : v 67 := u5x3 h.g19.c2466 b49 b53 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  exact u4x4 (d13114 v h) b4 (neg2 b72) b156 b2

theorem d13470 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u7x0 (d13461 v h) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b86 : ¬ v 86 := u9x0 (d13465 v h) b321 b45 (neg2 b41) b283 (neg2 b73) b281 b320 b2
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b37 : v 37 := u11x0 (d13468 v h) b43 (neg2 b41) (neg2 b21) b19 (neg2 b73) b3 b9 (neg2 b10) b75 (neg2 b1)
  have b312 : v 312 := u10x2 (d13464 v h) b86 (neg2 b37) (neg2 b41) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b18 : ¬ v 18 := u12x0 (d13469 v h) (neg2 b37) b155 (neg2 b21) (neg2 b17) b3 (neg2 b5) (neg2 b6) (neg2 b10) b58 b11 b2
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b22 : v 22 := u3x2 h.g47.c6624 (neg2 b284) (neg2 b248)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g41.c5523 b12 b122 b46 b194 (neg2 b248)

theorem d13471 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b21 : v 21 := u7x0 (d13461 v h) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b41 : ¬ v 41 := u7x0 (d13470 v h) (neg2 b73) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b57 : v 57 := u5x0 (d13376 v h) b3 b41 b58 (neg2 b158)
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b127 : v 127 := u9x3 (d13442 v h) (neg2 b21) (neg2 b4) b41 b283 (neg2 b73) (neg2 b10) b58 (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d13472 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 106 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  exact u4x4 (d7987 v h) b230 b3 b41 (neg2 b189)

theorem d13473 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 106 ∨ v 3 ∨ v 9 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b225 : ¬ v 225 := u6x0 (d10728 v h) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)
  have b37 : ¬ v 37 := u9x0 (d13472 v h) (neg2 b4) b41 (neg2 b106) b3 (neg2 b6) (neg2 b10) b58 (neg2 b1)
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b208 : ¬ v 208 := u5x3 h.g39.c5155 b9 b37 b153 b225
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13474 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 265 ∨ v 307 ∨ v 37 ∨ v 21 ∨ ¬ v 18 ∨ v 3 ∨ v 9 ∨ v 305 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b225 : v 225 := u5x4 h.g39.c5155 b9 b37 b153 (neg2 b208)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b306 : ¬ v 306 := u5x0 (d12744 v h) (neg2 b266) b261 (neg2 b18) (neg2 b158)
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d13475 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 37 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u6x0 (d13471 v h) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b59 : ¬ v 59 := u6x0 (d10631 v h) (neg2 b189) (neg2 b4) (neg2 b6) (neg2 b5) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b208 : ¬ v 208 := u10x0 (d13474 v h) b265 b307 b37 b21 (neg2 b18) b3 b9 b305 b2
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b347 : ¬ v 347 := u3x0 h.g52.c7146 (neg2 b244) b37
  have b53 : v 53 := u5x3 h.g40.c5159 b9 b37 b153 (neg2 b244)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b266 : ¬ v 266 := u5x1 (d12744 v h) (neg2 b306) b261 (neg2 b18) (neg2 b158)
  have b50 : ¬ v 50 := u4x2 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b53)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b34 : v 34 := u5x1 h.g35.c4437 b2 (neg2 b158) b50 b58
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b345 : ¬ v 345 := u3x0 h.g52.c7131 (neg2 b176) b38
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d13476 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u6x0 (d13471 v h) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b189 : ¬ v 189 := u8x0 (d13475 v h) b37 (neg2 b4) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b61 : v 61 := u5x4 h.g39.c5154 b9 b37 b153 b189
  have b244 : ¬ v 244 := u5x4 h.g39.c5153 b9 b37 b153 b189
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : v 307 := u10x2 (d13474 v h) (neg2 b208) b265 b37 b21 (neg2 b18) b3 b9 b305 b2
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d13477 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u6x0 (d13471 v h) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b41 : v 41 := u9x0 (d13473 v h) (neg2 b106) b3 b9 (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b37 : v 37 := u7x0 (d13476 v h) (neg2 b4) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b59 : ¬ v 59 := u6x0 (d10631 v h) (neg2 b189) (neg2 b4) (neg2 b6) (neg2 b5) (neg2 b1)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b204 : v 204 := u5x3 h.g36.c4593 b26 b34 (neg2 b158) b58
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b28 : v 28 := u10x7 (d13052 v h) b25 b270 b314 b342 b370 b271 (neg2 b204) (neg2 b6) (neg2 b5)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b80 : ¬ v 80 := u6x3 (d12995 v h) b25 b110 b29 b112 b66
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b27) (neg2 b28)
  have b68 : v 68 := u6x3 (d7588 v h) b25 b29 b80 b78 b66
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  exact u5x5 h.g9.c805 b2 b69 b11 b71 (neg2 b68)

theorem d13479 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 29 ∨ v 25 ∨ v 4 ∨ v 155 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  exact u5x5 h.g13.c1572 b25 b29 b66 b67 b68

theorem d13480 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 4 ∨ v 155 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b156 : v 156 := u7x0 (d13479 v h) b29 b25 b4 b155 b11 b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b68 : v 68 := u5x4 h.g13.c1572 b25 b29 b66 b67
  exact u4x4 (d7863 v h) b71 b2 b11 (neg2 b68)

theorem d13481 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 230 ∨ v 194 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d13482 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b73 : ¬ v 73 := u6x0 (d13471 v h) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b41 : v 41 := u9x0 (d13473 v h) (neg2 b106) b3 b9 (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b4 : ¬ v 4 := u6x0 (d13477 v h) (neg2 b5) (neg2 b10) b58 b75 (neg2 b1)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b27 : ¬ v 27 := u8x0 (d13480 v h) b4 b155 (neg2 b5) (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b7 : ¬ v 7 := u7x0 (d13481 v h) b230 b194 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u5x4 h.g37.c4795 b27 b132 b43 (neg2 b199)
  have b240 : v 240 := u5x4 h.g37.c4793 b27 b132 b43 (neg2 b199)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b34 : ¬ v 34 := u7x4 (d13057 v h) (neg2 b6) (neg2 b240) b7 b27 (neg2 b1) (neg2 b5)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d13483 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 3 ∨ v 4 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b37 : v 37 := u7x2 (d13467 v h) (neg2 b244) b306 b3 b9 b11 b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b59 : v 59 := u5x4 h.g36.c4666 b5 b35 b153 b189
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b12 : ¬ v 12 := u8x0 (d13460 v h) (neg2 b37) b189 (neg2 b59) b153 (neg2 b6) (neg2 b10) b11
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  exact u10x10 (d10129 v h) b12 (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2

theorem d13484 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ v 16 ∨ v 3 ∨ v 4 ∨ ¬ v 15 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u6x3 (d10281 v h) b4 b11 b273 b3 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d13485 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 48 ∨ v 16 ∨ ¬ v 9 ∨ ¬ v 18 ∨ v 196 ∨ v 68 ∨ ¬ v 15 ∨ ¬ v 76 ∨ v 5 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  have b56 : v 56 := u5x3 h.g44.c6178 b16 b122 b48 b230
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b49 : ¬ v 49 := u4x2 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b56)
  have b53 : ¬ v 53 := u4x2 h.g2.c165 (neg2 b9) (neg2 b15) (neg2 b56)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b67 : v 67 := u5x3 h.g19.c2466 b49 b53 b66 b68
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u5x5 (d13177 v h) b5 b196 (neg2 b67) b198 (neg2 b199)

theorem d13486 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 16 ∨ ¬ v 9 ∨ v 361 ∨ v 4 ∨ ¬ v 18 ∨ v 196 ∨ v 68 ∨ ¬ v 15 ∨ ¬ v 76 ∨ v 5 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b230 : v 230 := u12x0 (d13485 v h) b48 b16 (neg2 b9) (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 b58 (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b364 : ¬ v 364 := u3x0 h.g54.c7284 (neg2 b230) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b220 : ¬ v 220 := u3x1 h.g48.c6817 (neg2 b307) b16
  have b64 : v 64 := u5x4 h.g44.c6174 b16 b122 b48 b194
  have b363 : ¬ v 363 := u2x0 h.g54.c7274 b220
  have b61 : ¬ v 61 := u4x2 h.g2.c193 (neg2 b9) (neg2 b15) (neg2 b64)
  have b57 : ¬ v 57 := u4x2 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b64)
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  exact u4x4 (d7865 v h) b72 (neg2 b67) b11 b2

theorem d13487 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 4 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  exact u4x4 (d13114 v h) b4 (neg2 b72) b156 b2

theorem d13488 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 4 ∨ ¬ v 18 ∨ v 196 ∨ v 68 ∨ ¬ v 15 ∨ ¬ v 76 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b35 : v 35 := u5x1 h.g36.c4685 b5 b43 (neg2 b199) b225
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b9 : v 9 := u8x0 (d13483 v h) b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b48 : ¬ v 48 := u4x3 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45)
  exact u14x14 (d13486 v h) b48 b16 (neg2 b9) b361 b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 b58 b11 (neg2 b1)

theorem d13489 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 41 ∨ v 4 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g3.c284 (neg2 b10) (neg2 b41) (neg2 b45)
  exact u8x8 (d13483 v h) b9 b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)

theorem d13490 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 4 ∨ ¬ v 18 ∨ v 196 ∨ v 68 ∨ ¬ v 15 ∨ ¬ v 76 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : v 41 := u13x0 (d13488 v h) b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b9 : v 9 := u8x0 (d13483 v h) b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  exact u14x14 (d13486 v h) b48 b16 (neg2 b9) b361 b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 b58 b11 (neg2 b1)

theorem d13491 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : ¬ v 5 := u5x0 (d13482 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b41 : v 41 := u13x0 (d13488 v h) b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b45 : ¬ v 45 := u8x0 (d13489 v h) (neg2 b41) b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b3 : v 3 := u13x0 (d13490 v h) b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b61 : ¬ v 61 := u6x4 (d13402 v h) (neg2 b10) (neg2 b3) (neg2 b6) b58 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b46 : v 46 := u5x2 h.g18.c2323 b43 b45 b75 b48
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  exact u5x5 h.g21.c2973 b59 b61 b62 b75 b64

theorem d13492 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 45 ∨ ¬ v 41 ∨ v 48 ∨ v 24 ∨ ¬ v 17 ∨ ¬ v 197 ∨ v 311 ∨ v 19 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 15 ∨ ¬ v 76 ∨ v 127 ∨ v 159 ∨ v 309 ∨ v 173 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b46 : v 46 := u5x2 h.g18.c2323 b43 b45 b75 b48
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b235 : ¬ v 235 := u3x1 h.g49.c6854 (neg2 b312) b19
  have b244 : ¬ v 244 := u3x1 h.g49.c6856 (neg2 b312) b21
  have b53 : v 53 := u5x3 h.g40.c5284 b21 b127 b45 b235
  have b56 : v 56 := u5x3 h.g44.c6259 b24 b127 b48 b235
  have b136 : v 136 := u4x0 h.g39.c5097 b172 b208 b244
  have b9 : ¬ v 9 := u4x0 h.g2.c165 (neg2 b15) (neg2 b53) (neg2 b56)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d13493 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 45 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 17 ∨ v 19 ∨ v 21 ∨ ¬ v 4 ∨ v 5 ∨ ¬ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b312 : v 312 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b235 : ¬ v 235 := u3x1 h.g49.c6854 (neg2 b312) b19
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b53 : v 53 := u5x3 h.g40.c5284 b21 b127 b45 b235
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b50 : ¬ v 50 := u4x2 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b53)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b34 : v 34 := u5x1 h.g35.c4437 b2 (neg2 b158) b50 b58
  exact u9x9 (d10699 v h) b50 (neg2 b4) (neg2 b136) (neg2 b17) b5 (neg2 b41) (neg2 b34) b3 (neg2 b1)

theorem d13494 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 41 ∨ v 48 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d13482 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : v 4 := u5x0 (d13491 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b43 : v 43 := u18x0 (d13492 v h) b45 (neg2 b41) b48 b24 (neg2 b17) (neg2 b197) b311 b19 b21 (neg2 b74) (neg2 b15) (neg2 b76) b127 b159 b309 b173 b75
  have b312 : ¬ v 312 := u13x0 (d13493 v h) b45 (neg2 b41) b3 (neg2 b17) b19 b21 (neg2 b4) b5 (neg2 b10) b58 b11 (neg2 b1)
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b46 : ¬ v 46 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b43)
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b87 : ¬ v 87 := u5x3 h.g18.c2245 b42 b45 b46 b48
  have b174 : v 174 := u4x2 h.g27.c3606 (neg2 b176) b173 b175
  exact u2x2 h.g27.c3590 (neg2 b174) b87

theorem d13495 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 48 ∨ ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : ¬ v 5 := u5x0 (d13482 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : v 4 := u5x0 (d13491 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b45 : v 45 := u7x0 (d13494 v h) (neg2 b41) b48 (neg2 b10) b58 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b59 : v 59 := u9x4 (d13428 v h) b5 (neg2 b4) b9 b153 (neg2 b6) (neg2 b10) b58 (neg2 b1)
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b242 : v 242 := u8x5 (d12963 v h) (neg2 b74) b275 b243 b171 b170 b21 b273
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b73 : ¬ v 73 := u14x7 (d13449 v h) b163 b61 b127 (neg2 b57) b21 b283 b19 b3 b9 (neg2 b10) b58 b11 b2
  have b62 : v 62 := u5x2 h.g21.c2895 b58 b61 (neg2 b95) b64
  have b46 : v 46 := u5x2 h.g18.c2269 b43 b73 b75 b48
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d13496 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 3 ∨ v 67 ∨ ¬ v 4 ∨ v 68 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b34 : ¬ v 34 := u8x4 (d10738 v h) (neg2 b6) (neg2 b4) b5 b41 b153 b3 (neg2 b199)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d13497 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u5x0 (d13447 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d13482 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : v 4 := u5x0 (d13491 v h) (neg2 b10) b58 b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b41 : v 41 := u9x0 (d13496 v h) b3 b67 (neg2 b4) b68 b5 (neg2 b6) (neg2 b10) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u6x6 (d13495 v h) (neg2 b41) b48 (neg2 b10) b58 b75 (neg2 b1)

theorem d13498 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 225 ∨ ¬ v 256 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 15 ∨ v 5 ∨ ¬ v 4 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b194 : v 194 := u5x3 h.g44.c6173 b16 b122 b48 (neg2 b256)
  have b35 : v 35 := u5x1 h.g36.c4685 b5 b43 (neg2 b199) b225
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d13499 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 4 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b256 : v 256 := u2x1 h.g54.c7315 (neg2 b368)
  have b225 : ¬ v 225 := u3x1 h.g54.c7316 (neg2 b368) b17
  have b235 : ¬ v 235 := u3x1 h.g54.c7318 (neg2 b368) b19
  have b41 : ¬ v 41 := u10x0 (d13498 v h) b225 (neg2 b256) (neg2 b3) (neg2 b6) (neg2 b15) b5 (neg2 b4) b58 (neg2 b1)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d13500 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 329 ∨ v 249 ∨ ¬ v 67 ∨ v 41 ∨ v 3 ∨ v 94 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d13501 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b57 : v 57 := u5x0 (d13376 v h) b3 b41 b58 (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b71 : ¬ v 71 := u5x3 h.g10.c1087 b3 b10 b66 b68
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b67 : v 67 := u5x3 h.g10.c1084 b3 b10 b66 b68
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b96 : v 96 := u8x0 (d13500 v h) b329 b249 (neg2 b67) b41 b3 b94 b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6602 (neg2 b148) b24
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d13502 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 357 ∨ v 253 ∨ ¬ v 68 ∨ v 41 ∨ v 3 ∨ v 94 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d13503 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : v 57 := u5x0 (d13376 v h) b3 b41 b58 (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b68 : v 68 := u7x0 (d13501 v h) b41 (neg2 b6) (neg2 b5) b58 b75 (neg2 b1)
  have b71 : v 71 := u5x3 h.g9.c805 b2 b69 b11 (neg2 b68)
  have b13 : v 13 := u5x3 h.g9.c811 b2 b69 b11 (neg2 b68)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b95 : v 95 := u8x0 (d13502 v h) b357 b253 (neg2 b68) b41 b3 b94 b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6601 (neg2 b144) b23
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d13504 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 357 ∨ ¬ v 16 ∨ v 242 ∨ ¬ v 68 ∨ ¬ v 41 ∨ ¬ v 4 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u5x0 (d13499 v h) (neg2 b4) b58 b75 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  have b248 : v 248 := u2x1 h.g50.c6934 (neg2 b322)
  have b45 : v 45 := u5x1 h.g18.c2314 b43 (neg2 b86) b75 b48
  have b360 : ¬ v 360 := u3x0 h.g53.c7255 (neg2 b248) b11
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b208 : ¬ v 208 := u3x1 h.g53.c7246 (neg2 b359) b9
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13505 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 6 ∨ ¬ v 4 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u5x0 (d13499 v h) (neg2 b4) b58 b75 (neg2 b1)
  have b41 : v 41 := u6x0 (d13503 v h) (neg2 b6) (neg2 b5) b58 b75 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b71 : v 71 := u5x3 h.g9.c805 b2 b69 b11 (neg2 b68)
  have b13 : v 13 := u5x3 h.g9.c811 b2 b69 b11 (neg2 b68)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b86 : ¬ v 86 := u10x0 (d13504 v h) b357 (neg2 b16) b242 (neg2 b68) (neg2 b41) (neg2 b4) b58 b75 (neg2 b1)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b194 : v 194 := u5x3 h.g43.c5847 b14 b122 b47 b230
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d13506 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 376 ∨ v 329 ∨ v 249 ∨ v 48 ∨ v 16 ∨ ¬ v 67 ∨ v 377 ∨ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b256 : v 256 := u2x1 h.g55.c7398 (neg2 b378)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b194 : v 194 := u5x3 h.g44.c6173 b16 b122 b48 (neg2 b256)
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d13507 (v : Nat → Prop) (h : Inputs v) : v 148 ∨ v 329 ∨ v 249 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 67 ∨ v 43 ∨ ¬ v 41 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : ¬ v 148 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b157 : ¬ v 157 := u10x0 (d13506 v h) b376 b329 b249 b48 b16 (neg2 b67) b377 b58 b2
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b73 : v 73 := u5x1 h.g18.c2260 b43 (neg2 b86) b75 b48
  have b45 : v 45 := u5x1 h.g18.c2314 b43 (neg2 b86) b75 b48
  have b256 : ¬ v 256 := u3x1 h.g50.c6941 (neg2 b322) b48
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b283 : ¬ v 283 := u3x0 h.g47.c6618 (neg2 b220) b24
  have b230 : v 230 := u5x4 h.g44.c6175 b16 b122 b48 (neg2 b220)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  exact u6x6 (d13258 v h) b18 b281 (neg2 b230) b283 (neg2 b73) (neg2 b158)

theorem d13508 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 148 ∨ v 362 ∨ v 48 ∨ ¬ v 15 ∨ ¬ v 72 ∨ v 43 ∨ v 361 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b322 : v 322 := u4x3 h.g50.c6942 (neg2 b86) b320 b321
  have b73 : v 73 := u5x1 h.g18.c2260 b43 (neg2 b86) b75 b48
  have b235 : ¬ v 235 := u3x1 h.g50.c6937 (neg2 b322) b43
  have b256 : ¬ v 256 := u3x1 h.g50.c6941 (neg2 b322) b48
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b220 : ¬ v 220 := u5x3 h.g44.c6283 b24 (neg2 b148) b48 b235
  exact u2x2 h.g54.c7274 (neg2 b363) b220

theorem d13509 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 4 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u5x0 (d13499 v h) (neg2 b4) b58 b75 (neg2 b1)
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b41 : v 41 := u6x0 (d13503 v h) (neg2 b6) (neg2 b5) b58 b75 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b68 : ¬ v 68 := u6x0 (d13505 v h) (neg2 b6) (neg2 b4) b58 b75 (neg2 b1)
  have b71 : ¬ v 71 := u5x3 h.g10.c1087 b3 b10 b66 b68
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b67 : v 67 := u5x3 h.g10.c1084 b3 b10 b66 b68
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b148 : v 148 := u11x0 (d13507 v h) b329 b249 b16 (neg2 b15) (neg2 b67) b43 (neg2 b41) b58 b75 (neg2 b1)
  have b86 : ¬ v 86 := u10x0 (d13508 v h) (neg2 b148) b362 b48 (neg2 b15) (neg2 b72) b43 b361 b75 (neg2 b1)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b194 : v 194 := u5x3 h.g44.c6172 b16 b122 b48 b230
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d13510 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u5x0 (d13499 v h) (neg2 b4) b58 b75 (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d13509 v h) (neg2 b4) b58 b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b72 : ¬ v 72 := u5x4 h.g11.c1175 b6 b10 (neg2 b70) b75
  have b76 : v 76 := u5x4 h.g11.c1174 b6 b10 (neg2 b70) b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13511 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 5 ∨ v 4 ∨ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b3 : v 3 := u5x0 h.g10.c1087 b10 b66 (neg2 b71) b68
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b194 : v 194 := u5x3 h.g43.c5847 b14 b122 b47 b230
  have b95 : v 95 := u2x1 h.g32.c4054 (neg2 b246)
  have b12 : v 12 := u3x2 h.g32.c4056 (neg2 b246) (neg2 b71)
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b62 : v 62 := u5x2 h.g20.c2839 b58 b69 (neg2 b95) b72
  exact u4x4 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57) (neg2 b62)

theorem d13512 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 (d13510 v h) b58 b75 (neg2 b1)
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b71 : ¬ v 71 := u7x0 (d13511 v h) (neg2 b5) b4 b10 b58 b11 (neg2 b1)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b6 : v 6 := u5x0 h.g11.c1175 b10 (neg2 b70) b75 (neg2 b72)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13513 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 18 ∨ v 196 ∨ v 68 ∨ ¬ v 15 ∨ ¬ v 76 ∨ v 5 ∨ v 4 ∨ v 10 ∨ v 58 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b48 : v 48 := u14x0 (d13486 v h) b16 (neg2 b9) b361 b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 b58 b11 (neg2 b1)
  have b45 : v 45 := u3x2 h.g24.c3338 (neg2 b134) (neg2 b87)
  exact u4x4 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45) (neg2 b48)

theorem d13514 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b10 : ¬ v 10 := u4x0 (d13497 v h) b58 b75 (neg2 b1)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b4 : ¬ v 4 := u4x0 (d13510 v h) b58 b75 (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b5 : ¬ v 5 := u4x0 (d13512 v h) b58 b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b72 : ¬ v 72 := u12x0 (d13513 v h) (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 b4 b10 b58 b11 (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b48 : v 48 := u14x0 (d13486 v h) b16 (neg2 b9) b361 b4 (neg2 b18) b196 b68 (neg2 b15) (neg2 b76) b5 b58 b11 (neg2 b1)
  have b45 : v 45 := u3x2 h.g24.c3346 (neg2 b135) (neg2 b88)
  exact u4x4 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45) (neg2 b48)

theorem d13515 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 72 ∨ ¬ v 71 ∨ v 5 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b3 : v 3 := u5x0 h.g10.c1087 b10 b66 (neg2 b71) b68
  have b21 : v 21 := u8x6 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 (neg2 b70)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2979 b59 b61 b63 b64
  have b22 : ¬ v 22 := u4x1 h.g5.c487 (neg2 b18) (neg2 b58) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d13516 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 230 ∨ v 14 ∨ v 16 ∨ ¬ v 13 ∨ ¬ v 15 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  exact u4x4 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b47) (neg2 b48)

theorem d13517 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 13 ∨ v 67 ∨ v 5 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b194 : v 194 := u7x0 (d13516 v h) b230 b14 b16 (neg2 b13) (neg2 b15) b122
  have b4 : v 4 := u6x3 (d10001 v h) (neg2 b194) b11 b305 b273 b2
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d13518 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ v 67 ∨ ¬ v 18 ∨ v 68 ∨ ¬ v 58 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d13519 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 366 ∨ v 189 ∨ v 3 ∨ ¬ v 10 ∨ v 67 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 68 ∨ ¬ v 76 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b33 : v 33 := u9x1 (d13136 v h) b67 b17 b68 b3 (neg2 b18) (neg2 b6) b5 (neg2 b1)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  exact u5x5 h.g54.c7323 (neg2 b76) b365 b366 b367 b368

theorem d13520 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 71 ∨ v 5 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b10 : v 10 := u6x0 (d13515 v h) b72 (neg2 b71) b5 b75 (neg2 b1)
  have b3 : ¬ v 3 := u7x0 (d13517 v h) (neg2 b10) (neg2 b13) b67 b5 b75 (neg2 b1)
  have b4 : ¬ v 4 := u7x0 (d13518 v h) (neg2 b10) b67 (neg2 b18) b68 (neg2 b58) b66
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b9 : v 9 := u8x0 (d13483 v h) b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b57 : ¬ v 57 := u13x0 (d13519 v h) b366 b189 b3 (neg2 b10) b67 (neg2 b18) (neg2 b6) b68 (neg2 b76) b5 (neg2 b58) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d13521 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 72 ∨ ¬ v 71 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u4x4 (d13114 v h) b4 (neg2 b72) b156 b2

theorem d13522 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 5 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : v 72 := u5x0 (d13520 v h) (neg2 b71) b5 b75 (neg2 b1)
  have b4 : v 4 := u4x0 (d13521 v h) (neg2 b72) (neg2 b71) b2
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b10 : ¬ v 10 := u7x1 (d13518 v h) (neg2 b4) b67 (neg2 b18) b68 (neg2 b58) b66
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13523 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 3 ∨ v 67 ∨ ¬ v 18 ∨ v 68 ∨ ¬ v 58 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  exact u4x4 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58) (neg2 b61)

theorem d13524 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 156 ∨ ¬ v 3 ∨ v 67 ∨ ¬ v 18 ∨ v 196 ∨ ¬ v 6 ∨ v 68 ∨ ¬ v 76 ∨ v 195 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d13525 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 10 ∨ v 5 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x0 (d13522 v h) b5 b75 (neg2 b1)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b4 : ¬ v 4 := u7x0 (d13523 v h) (neg2 b3) b67 (neg2 b18) b68 (neg2 b58) b66
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b61 : ¬ v 61 := u12x0 (d13524 v h) (neg2 b156) (neg2 b3) b67 (neg2 b18) b196 (neg2 b6) b68 (neg2 b76) b195 (neg2 b58) (neg2 b1)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b62 : v 62 := u5x2 h.g21.c2973 b59 b61 b75 b64
  have b19 : ¬ v 19 := u7x0 (d13130 v h) b68 (neg2 b21) b67 (neg2 b6) b5 b66
  have b22 : ¬ v 22 := u4x1 h.g5.c487 (neg2 b18) (neg2 b58) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b248 : ¬ v 248 := u3x1 h.g54.c7321 (neg2 b368) b22
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u2x2 h.g49.c6851 (neg2 b312) b248

theorem d13526 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 18 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 76 ∨ v 5 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  exact u4x4 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18) (neg2 b19)

theorem d13527 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 67 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 68 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b17 : ¬ v 17 := u9x3 (d12749 v h) (neg2 b199) b2 b68 (neg2 b35) b67 (neg2 b19) b59 b101
  have b21 : ¬ v 21 := u7x2 (d13130 v h) (neg2 b19) b68 b67 (neg2 b6) b5 b66
  exact u5x5 h.g12.c1328 b17 b21 b66 b67 b68

theorem d13528 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 136 ∨ v 134 ∨ ¬ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  exact u4x4 h.g24.c3349 (neg2 b136) b133 b134 b135

theorem d13529 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b76 : v 76 := u4x1 (d7889 v h) b75 b11 b5
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b71 : ¬ v 71 := u4x0 (d13522 v h) b5 b75 (neg2 b1)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b67 : ¬ v 67 := u8x0 (d13526 v h) (neg2 b18) b196 (neg2 b6) (neg2 b76) b5 b11 (neg2 b1)
  have b10 : v 10 := u5x1 (d13525 v h) b67 b5 b75 (neg2 b1)
  have b4 : ¬ v 4 := u7x0 (d13518 v h) (neg2 b10) b67 (neg2 b18) b68 (neg2 b58) b66
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b19 : ¬ v 19 := u8x0 (d13527 v h) b67 (neg2 b18) (neg2 b6) b68 b5 (neg2 b58) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b41 : v 41 := u5x0 h.g17.c2141 b45 b66 b67 b68
  have b134 : ¬ v 134 := u3x0 h.g24.c3338 (neg2 b87) b45
  have b3 : ¬ v 3 := u4x0 h.g3.c282 (neg2 b6) (neg2 b41) (neg2 b43)
  have b9 : v 9 := u8x0 (d13483 v h) b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b273 : v 273 := u7x0 (d13484 v h) b16 b3 b4 (neg2 b15) b11 (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b21 : v 21 := u5x0 (d13528 v h) (neg2 b136) b134 (neg2 b74) (neg2 b76)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  exact u4x4 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57) (neg2 b58)

theorem d13530 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 17 ∨ v 10 ∨ v 61 ∨ v 3 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : ¬ v 72 := u3x1 h.g24.c3343 (neg2 b135) b10
  have b96 : ¬ v 96 := u3x1 h.g24.c3348 (neg2 b135) b61
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b113 : v 113 := u5x4 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76)
  have b291 : ¬ v 291 := u2x0 h.g47.c6677 b244
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b35 : ¬ v 35 := u3x1 (d12655 v h) (neg2 b113) (neg2 b5)
  have b290 : v 290 := u4x2 h.g47.c6685 (neg2 b81) b289 b291
  exact u3x3 h.g47.c6672 (neg2 b290) (neg2 b199) b35

theorem d13531 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 21 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b135 : ¬ v 135 := u9x0 (d13530 v h) b17 b10 b61 b3 (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b71 : ¬ v 71 := u3x1 h.g24.c3335 (neg2 b134) b10
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b4 : v 4 := u5x1 (d13264 v h) (neg2 b72) b10 b3 b2
  have b14 : v 14 := u5x3 h.g10.c1091 b3 b10 b66 (neg2 b72)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13532 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 134 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 74 ∨ ¬ v 5 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b134 : v 134 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b71 : ¬ v 71 := u3x1 h.g24.c3335 (neg2 b134) b10
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b4 : v 4 := u5x1 (d13264 v h) (neg2 b72) b10 b3 b2
  have b14 : v 14 := u5x3 h.g10.c1091 b3 b10 b66 (neg2 b72)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13534 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 273 ∨ ¬ v 21 ∨ ¬ v 106 ∨ ¬ v 18 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b41 : v 41 := u6x3 (d10281 v h) b4 b11 b273 b3 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b27 : ¬ v 27 := u8x0 (d13480 v h) b4 b155 (neg2 b5) (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b7 : ¬ v 7 := u7x0 (d13481 v h) b230 b194 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u5x4 h.g37.c4795 b27 b132 b43 (neg2 b199)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b71 : v 71 := u5x3 h.g9.c805 b2 b69 b11 (neg2 b68)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  exact u3x3 h.g25.c3476 (neg2 b156) (neg2 b71) b4

theorem d13535 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 10 ∨ v 3 ∨ v 155 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b72 : ¬ v 72 := u5x0 (d13264 v h) b4 b10 b3 b2
  have b68 : v 68 := u5x4 h.g10.c1084 b3 b10 b66 b67
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  exact u3x3 h.g25.c3476 (neg2 b156) (neg2 b71) b4

theorem d13536 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 59 ∨ ¬ v 4 ∨ v 10 ∨ v 61 ∨ v 3 ∨ ¬ v 58 ∨ v 11 ∨ v 75 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g10.c1084 b3 b10 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1086 b3 b10 b66 b67
  have b71 : v 71 := u5x3 h.g9.c805 b2 b69 b11 (neg2 b68)
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  have b62 : v 62 := u5x2 h.g21.c2973 b59 b61 b75 b64
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d13537 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 106 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b136 : ¬ v 136 := u7x0 (d13531 v h) (neg2 b21) (neg2 b6) (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u7x0 (d13534 v h) b273 (neg2 b21) (neg2 b106) (neg2 b18) b75 (neg2 b1)
  have b4 : v 4 := u6x0 (d13535 v h) b10 b3 b155 b11 b2
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b67 : v 67 := u10x0 (d13536 v h) b59 (neg2 b4) b10 b61 b3 (neg2 b58) b11 b75 b2
  have b68 : ¬ v 68 := u4x2 (d7866 v h) (neg2 b67) b11 b2
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13538 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 250 ∨ ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 18 ∨ ¬ v 74 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13539 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 21 ∨ v 3 ∨ ¬ v 106 ∨ ¬ v 76 ∨ ¬ v 74 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b134 : ¬ v 134 := u9x1 (d13532 v h) b10 b3 (neg2 b6) (neg2 b76) (neg2 b74) (neg2 b5) b11 b2
  have b4 : v 4 := u6x0 (d13535 v h) b10 b3 b155 b11 b2
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b14 : ¬ v 14 := u8x0 (d13538 v h) b250 (neg2 b4) (neg2 b6) (neg2 b76) (neg2 b18) (neg2 b74) (neg2 b5)
  have b72 : ¬ v 72 := u5x4 h.g10.c1091 b3 b10 b66 b14
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  exact u10x10 (d12090 v h) (neg2 b76) b242 b170 b206 b134 b169 b205 b241 b133 b21

theorem d13540 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 355 ∨ v 94 ∨ v 356 ∨ v 61 ∨ v 21 ∨ ¬ v 76 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u5x0 h.g12.c1329 b21 b66 b67 (neg2 b76)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d13541 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 9 ∨ v 241 ∨ v 205 ∨ v 133 ∨ v 169 ∨ v 21 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  exact u10x10 (d12090 v h) (neg2 b76) b242 b170 b206 b134 b169 b205 b241 b133 b21

theorem d13542 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 94 ∨ v 67 ∨ v 21 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 18 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : v 17 := u5x0 h.g12.c1329 b21 b66 b67 (neg2 b76)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b71 : v 71 := u5x3 h.g9.c805 b2 b69 b11 (neg2 b68)
  have b13 : v 13 := u5x3 h.g9.c811 b2 b69 b11 (neg2 b68)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  exact u10x10 (d13540 v h) b67 b355 b94 b356 b61 b21 (neg2 b76) (neg2 b18) (neg2 b58) b66

theorem d13543 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 10 ∨ v 155 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b41 : v 41 := u6x3 (d10281 v h) b4 b11 b273 b3 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b27 : ¬ v 27 := u8x0 (d13480 v h) b4 b155 (neg2 b5) (neg2 b6) (neg2 b10) b11 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b7 : ¬ v 7 := u7x0 (d13481 v h) b230 b194 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b1)
  have b132 : v 132 := u5x1 h.g37.c4795 b27 b43 (neg2 b199) b59
  exact u2x2 (d8049 v h) (neg2 b132) b7

theorem d13544 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b21 : ¬ v 21 := u6x0 (d13537 v h) (neg2 b106) (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b10 : v 10 := u10x0 (d13539 v h) b21 b3 (neg2 b106) (neg2 b76) (neg2 b74) (neg2 b5) (neg2 b58) b11 b2
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b67 : ¬ v 67 := u8x0 (d13541 v h) b9 b241 b205 b133 b169 b21 (neg2 b76)
  have b17 : v 17 := u5x0 h.g12.c1329 b21 b66 b67 (neg2 b76)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b61 : ¬ v 61 := u6x0 (d13543 v h) (neg2 b10) b155 (neg2 b6) b75 (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b94 : v 94 := u10x1 (d13542 v h) b61 b67 b21 b155 (neg2 b6) (neg2 b76) (neg2 b18) b75 (neg2 b1)
  have b71 : v 71 := u5x3 h.g9.c805 b2 b69 b11 (neg2 b68)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d13545 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 67 ∨ ¬ v 197 ∨ v 57 ∨ ¬ v 73 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b13 : v 13 := u4x1 (d7869 v h) b11 (neg2 b68) b2
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b6 : v 6 := u3x2 h.g28.c3741 (neg2 b197) (neg2 b71)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d13546 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 21 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b155 : ¬ v 155 := u8x0 (d13359 v h) (neg2 b71) b21 (neg2 b6) (neg2 b58) (neg2 b61) b75 b101
  have b10 : ¬ v 10 := u6x1 (d13543 v h) (neg2 b61) b155 (neg2 b6) b75 (neg2 b1)
  have b134 : ¬ v 134 := u9x1 (d13532 v h) b10 b3 (neg2 b6) (neg2 b76) (neg2 b74) (neg2 b5) b11 b2
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  exact u10x10 (d12090 v h) (neg2 b76) b242 b170 b206 b134 b169 b205 b241 b133 b21

theorem d13547 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 67 ∨ v 21 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u5x0 (d13544 v h) (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b61 : v 61 := u8x0 (d13545 v h) b67 (neg2 b197) b57 (neg2 b73) (neg2 b76) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b71 : ¬ v 71 := u8x0 (d13546 v h) (neg2 b6) (neg2 b61) b21 (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b4 : ¬ v 4 := u7x0 (d13518 v h) (neg2 b10) b67 (neg2 b18) b68 (neg2 b58) b66
  have b155 : v 155 := u6x2 (d13543 v h) (neg2 b61) (neg2 b10) (neg2 b6) b75 (neg2 b1)
  exact u3x3 h.g25.c3468 (neg2 b155) (neg2 b70) b4

theorem d13548 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 21 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u5x0 (d13544 v h) (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b61 : v 61 := u8x0 (d13545 v h) b67 (neg2 b197) b57 (neg2 b73) (neg2 b76) b75 (neg2 b1)
  have b6 : ¬ v 6 := u7x0 (d13547 v h) b67 b21 (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b4 : ¬ v 4 := u7x0 (d13518 v h) (neg2 b10) b67 (neg2 b18) b68 (neg2 b58) b66
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b3 : v 3 := u7x0 (d13271 v h) b9 b42 b41 (neg2 b58) (neg2 b61) b2
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d13549 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 114 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u5x0 (d13544 v h) (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b67 : v 67 := u6x0 (d13548 v h) b21 (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x2 (d7866 v h) (neg2 b67) b11 b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b9 : v 9 := u8x1 (d13541 v h) (neg2 b67) b241 b205 b133 b169 b21 (neg2 b76)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g28.c3744 (neg2 b197) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  exact u5x5 h.g15.c1819 b33 b37 b66 (neg2 b83) b68

theorem d13550 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 197 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 18 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b67 : v 67 := u8x1 (d13545 v h) b61 (neg2 b197) b57 (neg2 b73) (neg2 b76) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x2 (d7866 v h) (neg2 b67) b11 b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b18) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  exact u5x5 h.g10.c1091 b3 b10 b66 b14 (neg2 b72)

theorem d13551 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u5x0 (d13544 v h) (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b21 : ¬ v 21 := u7x0 (d13550 v h) (neg2 b197) (neg2 b73) (neg2 b76) (neg2 b18) b75 (neg2 b1)
  have b67 : v 67 := u6x0 (d13548 v h) b21 (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b114 : v 114 := u6x1 (d13549 v h) b21 (neg2 b76) (neg2 b74) b75 (neg2 b1)
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b3 : v 3 := u2x0 (d12928 v h) (neg2 b114)
  exact u4x4 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d13552 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b73 : v 73 := u5x1 h.g10.c1120 b6 (neg2 b70) b75 b76
  exact u2x2 (d7926 v h) (neg2 b73) b17

theorem d13553 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 174 ∨ v 246 ∨ v 210 ∨ ¬ v 72 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d13554 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 62 ∨ ¬ v 4 ∨ ¬ v 72 ∨ v 76 ∨ ¬ v 58 ∨ v 75 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b59 : v 59 := u5x0 h.g21.c2917 b73 b62 b75 b76
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d13555 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 4 ∨ ¬ v 67 ∨ ¬ v 18 ∨ v 112 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c205 (neg2 b4) (neg2 b18) (neg2 b20)
  have b110 : v 110 := u4x3 (d12032 v h) b7 (neg2 b67) b112
  exact u3x3 h.g22.c3170 (neg2 b110) (neg2 b70) b8

theorem d13556 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b15 : v 15 := u4x3 (d7867 v h) (neg2 b67) b2 b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b12 : v 12 := u6x0 (d13553 v h) b174 b246 b210 (neg2 b72) b11
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b73 : v 73 := u8x0 (d13554 v h) b62 (neg2 b4) (neg2 b72) b76 (neg2 b58) b75 (neg2 b70)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b20 : ¬ v 20 := u7x0 (d13555 v h) (neg2 b17) (neg2 b4) (neg2 b67) (neg2 b18) b112 (neg2 b1)
  have b23 : v 23 := u5x3 h.g13.c1489 b20 (neg2 b73) b22 b24
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c208 (neg2 b4) (neg2 b18) (neg2 b23)
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13557 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 249 ∨ ¬ v 17 ∨ ¬ v 4 ∨ ¬ v 18 ∨ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c208 (neg2 b4) (neg2 b18) (neg2 b23)
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b72 : v 72 := u4x0 (d7868 v h) b13 b11 b2
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13558 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 73 ∨ v 57 ∨ ¬ v 4 ∨ v 67 ∨ ¬ v 74 ∨ ¬ v 58 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b68 : v 68 := u7x4 (d13518 v h) (neg2 b4) (neg2 b10) b67 (neg2 b18) (neg2 b58) b66
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  exact u7x7 (d13453 v h) (neg2 b71) b145 b217 b16 b253 b254 b2

theorem d13559 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 17 ∨ ¬ v 4 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b23 : ¬ v 23 := u7x0 (d13557 v h) b249 (neg2 b17) (neg2 b4) (neg2 b18) b11 (neg2 b1)
  have b3 : ¬ v 3 := u5x0 (d13552 v h) (neg2 b4) (neg2 b74) b75 (neg2 b1)
  have b67 : ¬ v 67 := u4x0 (d13556 v h) (neg2 b74) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u9x0 (d13558 v h) (neg2 b73) b57 (neg2 b4) b67 (neg2 b74) (neg2 b58) b11 b2
  have b68 : v 68 := u5x4 h.g10.c1084 b3 b10 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1086 b3 b10 b66 b67
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b24 : ¬ v 24 := u4x3 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b18)
  have b20 : v 20 := u5x0 h.g13.c1480 (neg2 b73) (neg2 b74) b23 b24
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c205 (neg2 b4) (neg2 b18) (neg2 b20)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d13560 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 12 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d13561 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ ¬ v 4 ∨ v 67 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  exact u7x7 (d13518 v h) (neg2 b4) (neg2 b10) b67 (neg2 b18) b68 (neg2 b58) b66

theorem d13562 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 4 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b67 : ¬ v 67 := u4x0 (d13556 v h) (neg2 b74) b75 (neg2 b1)
  have b3 : ¬ v 3 := u5x0 (d13552 v h) (neg2 b4) (neg2 b74) b75 (neg2 b1)
  have b68 : v 68 := u7x0 (d13561 v h) b3 (neg2 b4) b67 (neg2 b18) (neg2 b58) b66
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b59 : v 59 := u5x0 h.g21.c2971 b61 b62 b75 b76
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b73 : ¬ v 73 := u9x1 (d13558 v h) (neg2 b10) b57 (neg2 b4) b67 (neg2 b74) (neg2 b58) b11 b2
  exact u5x5 h.g10.c1120 b6 b73 (neg2 b70) b75 b76

theorem d13563 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b67 : ¬ v 67 := u4x0 (d13556 v h) (neg2 b74) b75 (neg2 b1)
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u5x0 (d13552 v h) (neg2 b4) (neg2 b74) b75 (neg2 b1)
  have b68 : v 68 := u7x0 (d13561 v h) b3 (neg2 b4) b67 (neg2 b18) (neg2 b58) b66
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b10 : ¬ v 10 := u5x0 (d13562 v h) (neg2 b4) (neg2 b74) b75 (neg2 b1)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b73 : v 73 := u5x1 h.g21.c2917 b59 b62 b75 b76
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  exact u6x6 (d13559 v h) (neg2 b73) (neg2 b17) (neg2 b4) (neg2 b74) b75 (neg2 b1)

theorem d13564 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x0 (d13563 v h) (neg2 b74) b75 (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b3 : v 3 := u6x2 (d13535 v h) b4 b10 b155 b11 b2
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13565 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 4 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  exact u3x3 h.g25.c3476 (neg2 b156) (neg2 b71) b4

theorem d13566 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 (d13563 v h) (neg2 b74) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b10 : v 10 := u4x0 (d13564 v h) (neg2 b74) b75 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b67 : ¬ v 67 := u4x0 (d13556 v h) (neg2 b74) b75 (neg2 b1)
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : ¬ v 6 := u6x3 (d13543 v h) (neg2 b61) (neg2 b10) b155 b75 (neg2 b1)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b73 : v 73 := u5x1 h.g10.c1120 b6 (neg2 b70) b75 b76
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b3 : v 3 := u7x0 (d13271 v h) b9 b42 b41 (neg2 b58) (neg2 b61) b2
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b37 : v 37 := u5x1 h.g40.c5317 b21 b163 (neg2 b208) b235
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b37)
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b225 : ¬ v 225 := u8x4 (d8378 v h) b33 b374 b346 b318 b373 b345 b317
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d13567 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b76 : ¬ v 76 := u4x0 (d13551 v h) (neg2 b74) b75 (neg2 b1)
  have b67 : ¬ v 67 := u4x0 (d13556 v h) (neg2 b74) b75 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 (d13563 v h) (neg2 b74) b75 (neg2 b1)
  have b10 : v 10 := u4x0 (d13564 v h) (neg2 b74) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b61 : ¬ v 61 := u4x0 (d13566 v h) (neg2 b74) b75 (neg2 b1)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u5x0 h.g10.c1120 b73 (neg2 b70) b75 b76
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b273 : v 273 := u7x1 (d13534 v h) (neg2 b10) (neg2 b21) (neg2 b106) (neg2 b18) b75 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d13568 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 57 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b15 : ¬ v 15 := u7x2 (d13078 v h) b61 b68 b67 b75 b74 (neg2 b1)
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b76 : v 76 := u5x4 h.g21.c2953 b59 b61 b74 b75
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b256 : v 256 := u2x1 h.g54.c7315 (neg2 b368)
  have b235 : ¬ v 235 := u3x1 h.g54.c7318 (neg2 b368) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6626 (neg2 b256) b24
  have b281 : v 281 := u5x1 h.g47.c6627 (neg2 b73) b282 b283 b284
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  have b127 : ¬ v 127 := u3x1 h.g46.c6598 (neg2 b281) b19
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b56 : ¬ v 56 := u4x1 h.g9.c769 (neg2 b50) (neg2 b58) (neg2 b64)
  exact u5x5 h.g44.c6242 b24 b127 b163 b56 (neg2 b256)

theorem d13569 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 61 ∨ ¬ v 57 ∨ v 68 ∨ v 67 ∨ ¬ v 58 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d13570 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b61 : v 61 := u6x0 (d13568 v h) (neg2 b57) b68 b67 b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b235 : ¬ v 235 := u3x1 h.g47.c6622 (neg2 b284) b19
  have b50 : ¬ v 50 := u7x0 (d13569 v h) (neg2 b61) (neg2 b57) b68 b67 (neg2 b58) b66
  have b34 : v 34 := u5x1 h.g35.c4516 b18 (neg2 b158) b50 b235
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13571 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 50 ∨ v 18 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4516 b18 (neg2 b158) b50 b235
  have b127 : v 127 := u5x1 h.g35.c4462 b18 (neg2 b158) b50 b235
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b76 : v 76 := u5x4 h.g16.c1978 b35 b37 b74 b75
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b256 : v 256 := u2x1 h.g54.c7315 (neg2 b368)
  exact u3x3 h.g47.c6626 (neg2 b284) (neg2 b256) b24

theorem d13572 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 76 ∨ ¬ v 9 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b33)
  exact u5x5 h.g16.c1978 b35 b37 b74 b75 b76

theorem d13573 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 18 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b235 : v 235 := u7x0 (d13571 v h) b50 b18 b68 b67 b75 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b281 : v 281 := u5x1 h.g47.c6627 (neg2 b73) b282 b283 b284
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b33 : ¬ v 33 := u5x0 (d13572 v h) b76 (neg2 b9) b75 (neg2 b1)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d13574 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b50 : v 50 := u6x0 (d13573 v h) b18 b68 b67 b75 (neg2 b1)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b76 : v 76 := u5x4 h.g19.c2628 b51 b53 b74 b75
  have b56 : v 56 := u5x4 h.g19.c2630 b51 b53 b74 b75
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b24 : ¬ v 24 := u4x1 h.g5.c455 (neg2 b17) (neg2 b49) (neg2 b56)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b256 : v 256 := u2x1 h.g54.c7315 (neg2 b368)
  have b235 : ¬ v 235 := u3x1 h.g54.c7318 (neg2 b368) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6626 (neg2 b256) b24
  have b281 : v 281 := u5x1 h.g47.c6627 (neg2 b73) b282 b283 b284
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  have b127 : ¬ v 127 := u3x1 h.g46.c6598 (neg2 b281) b19
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b163 : v 163 := u5x2 h.g43.c5916 b23 b127 b55 b235
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  exact u7x7 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93 b59

theorem d13575 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 18 ∨ ¬ v 61 ∨ v 68 ∨ v 67 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13576 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 235 ∨ v 126 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b18 : v 18 := u5x0 (d13574 v h) b68 b67 b75 (neg2 b1)
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  have b53 : ¬ v 53 := u6x0 (d13281 v h) (neg2 b9) b34 (neg2 b58) (neg2 b61) (neg2 b1)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b127 : v 127 := u5x1 h.g40.c5266 b21 b163 b53 b235
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b89 : ¬ v 89 := u3x1 h.g22.c3133 (neg2 b105) b51
  have b92 : ¬ v 92 := u5x4 h.g19.c2629 b51 b53 b74 b75
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g24.c3281 (neg2 b125) b51
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d13577 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 126 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b368 : v 368 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b18 : v 18 := u5x0 (d13574 v h) b68 b67 b75 (neg2 b1)
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b235 : ¬ v 235 := u3x1 h.g54.c7318 (neg2 b368) b19
  have b244 : ¬ v 244 := u3x1 h.g54.c7320 (neg2 b368) b21
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b9 : ¬ v 9 := u7x0 (d13576 v h) b235 b126 b68 b67 b75 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b282 : v 282 := u5x2 h.g47.c6627 (neg2 b73) b281 b283 b284
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b172 : v 172 := u2x1 h.g46.c6603 (neg2 b282)
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b127 : v 127 := u5x1 h.g40.c5272 b21 (neg2 b172) (neg2 b208) b235
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b6 : ¬ v 6 := u6x3 (d13543 v h) (neg2 b61) (neg2 b10) b155 b75 (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d13580 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 15 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  exact u5x5 h.g11.c1176 b6 b10 (neg2 b70) b75 b16

theorem d13581 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 198 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b18 : v 18 := u5x0 (d13574 v h) b68 b67 b75 (neg2 b1)
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  have b147 : v 147 := u4x3 h.g25.c3424 (neg2 b148) b145 b146
  have b83 : v 83 := u2x1 h.g25.c3416 (neg2 b147)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b10 : v 10 := u6x0 (d13580 v h) (neg2 b15) b68 b67 b75 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b6 : ¬ v 6 := u6x3 (d13543 v h) (neg2 b61) (neg2 b10) b155 b75 (neg2 b1)
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13582 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 76 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b368 : ¬ v 368 := u6x0 (d13577 v h) b126 b68 b67 b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b148 : ¬ v 148 := u6x0 (d13581 v h) b198 b68 b67 b75 (neg2 b1)
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u6x3 (d13543 v h) (neg2 b61) (neg2 b10) b155 b75 (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b9 : ¬ v 9 := u7x0 (d13576 v h) b235 b126 b68 b67 b75 (neg2 b1)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b3 : ¬ v 3 := u4x2 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b16)
  exact u7x7 (d13271 v h) b3 b9 b42 b41 (neg2 b58) (neg2 b61) b2

theorem d13583 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b10 : ¬ v 10 := u6x0 (d13582 v h) (neg2 b76) b68 b67 b75 (neg2 b1)
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b15 : ¬ v 15 := u6x1 (d13580 v h) b10 b68 b67 b75 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b71 : v 71 := u4x0 (d7864 v h) b2 b15 b11
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13584 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u5x0 (d13583 v h) b68 b67 b75 (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13585 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u5x0 (d13570 v h) b68 b67 b75 (neg2 b1)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b18 : v 18 := u5x0 (d13574 v h) b68 b67 b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b10 : v 10 := u5x0 (d13584 v h) b68 b67 b75 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u6x3 (d13543 v h) (neg2 b61) (neg2 b10) b155 b75 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b3 : v 3 := u5x3 (d10288 v h) b42 b34 b41 b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b37 : v 37 := u5x1 h.g40.c5317 b21 b163 (neg2 b208) b235
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b33 : ¬ v 33 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b37)
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b225 : ¬ v 225 := u8x4 (d8378 v h) b33 b374 b346 b318 b373 b345 b317
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d13586 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 61 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : v 68 := u4x0 (d13585 v h) b67 b75 (neg2 b1)
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b145 : ¬ v 145 := u2x0 (d7944 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  exact u7x7 (d13453 v h) (neg2 b71) b145 b217 b16 b253 b254 b2

theorem d13587 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b68 : v 68 := u4x0 (d13585 v h) b67 b75 (neg2 b1)
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b59 : ¬ v 59 := u5x0 (d13586 v h) b61 b67 b75 (neg2 b1)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b76 : v 76 := u5x4 h.g21.c2953 b59 b61 b74 b75
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b365 : v 365 := u5x1 h.g54.c7323 (neg2 b76) b366 b367 b368
  have b148 : v 148 := u2x1 h.g54.c7291 (neg2 b365)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  exact u3x3 h.g25.c3403 (neg2 b145) (neg2 b73) b24

theorem d13588 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 206 ∨ v 242 ∨ v 172 ∨ v 241 ∨ v 205 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13589 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u4x0 (d13585 v h) b67 b75 (neg2 b1)
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b13 : v 13 := u4x1 (d7869 v h) b11 (neg2 b68) b2
  have b4 : v 4 := u4x1 (d13565 v h) (neg2 b68) b11 b2
  have b61 : v 61 := u4x0 (d13587 v h) b67 b75 (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b9 : v 9 := u7x0 (d13588 v h) b206 b242 b172 b241 b205 (neg2 b68)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b33 : ¬ v 33 := u5x0 (d13572 v h) b76 (neg2 b9) b75 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b53 : ¬ v 53 := u6x0 (d13281 v h) (neg2 b9) b34 (neg2 b58) (neg2 b61) (neg2 b1)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d13590 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 9 ∨ v 10 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : v 67 := u3x0 (d13589 v h) b75 (neg2 b1)
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u5x0 h.g11.c1175 b10 (neg2 b70) b75 (neg2 b72)
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x2 (d7866 v h) (neg2 b67) b11 b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b15 : v 15 := u4x3 (d7867 v h) (neg2 b67) b2 b11
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b253 : ¬ v 253 := u3x0 h.g33.c4099 (neg2 b73) b24
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6595 (neg2 b281)
  have b148 : ¬ v 148 := u3x1 h.g46.c6602 (neg2 b281) b24
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b61 : v 61 := u3x2 h.g24.c3340 (neg2 b134) (neg2 b95)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  exact u4x4 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57) (neg2 b61)

theorem d13591 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 10 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : v 67 := u3x0 (d13589 v h) b75 (neg2 b1)
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u5x0 h.g11.c1175 b10 (neg2 b70) b75 (neg2 b72)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b15 : v 15 := u4x3 (d7867 v h) (neg2 b67) b2 b11
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b281 : ¬ v 281 := u5x0 (d13590 v h) (neg2 b9) b10 b75 (neg2 b1)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b244 : v 244 := u2x1 h.g47.c6619 (neg2 b284)
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b37 : v 37 := u3x2 h.g32.c4034 (neg2 b242) (neg2 b83)
  have b220 : v 220 := u2x1 h.g54.c7274 (neg2 b363)
  have b40 : ¬ v 40 := u4x3 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37)
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  exact u3x3 h.g30.c3885 (neg2 b219) (neg2 b83) b40

theorem d13592 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : v 67 := u3x0 (d13589 v h) b75 (neg2 b1)
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b9 : ¬ v 9 := u4x0 (d13591 v h) b10 b75 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13594 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b67 : v 67 := u3x0 (d13589 v h) b75 (neg2 b1)
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b10 : v 10 := u3x0 (d13592 v h) b75 (neg2 b1)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b68 : ¬ v 68 := u4x2 (d7866 v h) (neg2 b67) b11 b2
  have b5 : v 5 := u3x0 (d13529 v h) b75 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13595 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b11 : ¬ v 11 := u3x0 (d13431 v h) b75 (neg2 b1)
  have b58 : v 58 := u3x0 (d13514 v h) b75 (neg2 b1)
  have b74 : ¬ v 74 := u3x0 (d13567 v h) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b67 : v 67 := u3x0 (d13589 v h) b75 (neg2 b1)
  have b68 : ¬ v 68 := u4x2 (d7866 v h) (neg2 b67) b11 b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b15 : v 15 := u4x3 (d7867 v h) (neg2 b67) b2 b11
  have b4 : v 4 := u4x1 (d13487 v h) (neg2 b67) b11 b2
  have b10 : v 10 := u3x0 (d13592 v h) b75 (neg2 b1)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d13594 v h) b75 (neg2 b1)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b57 : ¬ v 57 := u4x2 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b64)
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b13 : ¬ v 13 := u4x0 h.g2.c196 (neg2 b15) (neg2 b63) (neg2 b64)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13596 (v : Nat → Prop) (h : Inputs v) : v 144 ∨ ¬ v 13 ∨ v 252 ∨ v 180 ∨ ¬ v 67 ∨ v 266 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b5 : v 5 := u3x2 h.g51.c7012 (neg2 b331) (neg2 b199)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : ¬ v 267 := u3x0 h.g45.c6485 (neg2 b216) b23
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d13597 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 267 ∨ ¬ v 6 ∨ ¬ v 337 ∨ v 255 ∨ v 253 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : v 337 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x1 (d8076 v h) (neg2 b337)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b148 : ¬ v 148 := u3x1 h.g51.c7066 (neg2 b337) b24
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  exact u4x4 h.g33.c4120 (neg2 b256) b253 b254 b255

theorem d13598 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 255 ∨ v 246 ∨ v 14 ∨ ¬ v 63 ∨ ¬ v 67 ∨ v 68 ∨ v 163 ∨ v 93 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b144 : v 144 := u7x0 (d13596 v h) (neg2 b13) b252 b180 (neg2 b67) b266 (neg2 b1)
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b213 : ¬ v 213 := u3x0 h.g30.c3844 (neg2 b81) b39
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b17 : v 17 := u2x1 (d8076 v h) (neg2 b337)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b265 : ¬ v 265 := u3x0 h.g45.c6469 (neg2 b144) b23
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b73 : ¬ v 73 := u3x1 h.g25.c3378 (neg2 b141) b23
  have b6 : v 6 := u5x0 h.g10.c1127 b73 (neg2 b70) b14 (neg2 b72)
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b15 : ¬ v 15 := u8x0 (d13597 v h) (neg2 b5) (neg2 b267) (neg2 b6) (neg2 b337) b255 b253 (neg2 b1)
  have b11 : v 11 := u5x2 h.g9.c863 b2 b9 (neg2 b67) b15
  have b62 : ¬ v 62 := u4x2 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b63)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b212 : ¬ v 212 := u5x3 h.g42.c5644 b22 b38 b163 b62
  have b140 : ¬ v 140 := u3x1 h.g51.c7065 (neg2 b337) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d13599 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 59 ∨ ¬ v 4 ∨ ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b144 : v 144 := u7x0 (d13596 v h) (neg2 b13) b252 b180 (neg2 b67) b266 (neg2 b1)
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b213 : ¬ v 213 := u3x0 h.g30.c3844 (neg2 b81) b39
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b17 : v 17 := u2x1 (d8076 v h) (neg2 b337)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b73 : ¬ v 73 := u3x1 h.g25.c3378 (neg2 b141) b23
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b5 : ¬ v 5 := u11x0 (d13598 v h) b255 b246 b14 (neg2 b63) (neg2 b67) b68 b163 b93 (neg2 b72) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  exact u3x3 h.g29.c3754 (neg2 b198) (neg2 b96) b59

theorem d13600 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 246 ∨ ¬ v 13 ∨ v 252 ∨ v 14 ∨ ¬ v 68 ∨ v 266 ∨ ¬ v 4 ∨ v 245 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x1 (d7866 v h) (neg2 b67) (neg2 b68) b2
  have b144 : v 144 := u7x0 (d13596 v h) (neg2 b13) b252 b180 (neg2 b67) b266 (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b305 : ¬ v 305 := u3x0 h.g48.c6800 (neg2 b144) b14
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b213 : ¬ v 213 := u3x0 h.g30.c3844 (neg2 b81) b39
  have b173 : ¬ v 173 := u3x0 h.g27.c3587 (neg2 b81) b38
  have b209 : ¬ v 209 := u3x0 h.g29.c3819 (neg2 b81) b38
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b17 : v 17 := u2x1 (d8076 v h) (neg2 b337)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b73 : ¬ v 73 := u3x1 h.g25.c3378 (neg2 b141) b23
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u5x0 h.g10.c1127 b73 (neg2 b70) b14 (neg2 b72)
  have b84 : ¬ v 84 := u10x0 (d11346 v h) b173 b209 b210 b174 b246 b305 b245 (neg2 b70) b38
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b197 : ¬ v 197 := u7x0 (d12417 v h) (neg2 b107) (neg2 b70) (neg2 b6) (neg2 b5) (neg2 b17) b116
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b76 : v 76 := u5x4 h.g16.c1948 b35 b73 b38 b39
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3750 (neg2 b198) (neg2 b76) b19

theorem d13601 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 5 ∨ v 381 ∨ v 380 ∨ v 196 ∨ v 235 ∨ v 340 ∨ ¬ v 13 ∨ v 338 ∨ v 163 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b379 : ¬ v 379 := u3x0 (d13201 v h) (neg2 b144) (neg2 b1)
  have b55 : v 55 := u5x3 h.g43.c5943 b23 (neg2 b144) b163 b235
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u2x2 h.g28.c3723 (neg2 b195) b89

theorem d13602 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 381 ∨ v 380 ∨ v 196 ∨ v 235 ∨ v 340 ∨ ¬ v 13 ∨ v 338 ∨ v 163 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : ¬ v 17 := u11x0 (d13601 v h) (neg2 b5) b381 b380 b196 b235 b340 (neg2 b13) b338 b163 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d13603 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 59 ∨ ¬ v 4 ∨ ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u8x0 (d13599 v h) b59 (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b13 : v 13 := u6x4 (d8401 v h) (neg2 b68) b214 b180 b250 b249
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b67 : ¬ v 67 := u11x0 (d13600 v h) b246 (neg2 b13) b252 b14 (neg2 b68) b266 (neg2 b4) b245 (neg2 b72) (neg2 b1)
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b5 : ¬ v 5 := u10x0 (d13602 v h) b381 b380 b196 b235 b340 (neg2 b13) b338 b163 (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b351 : v 351 := u4x1 h.g53.c7199 (neg2 b91) b352 b353
  have b49 : v 49 := u2x1 (d8079 v h) (neg2 b351)
  have b56 : v 56 := u3x2 h.g53.c7182 (neg2 b351) (neg2 b148)
  exact u4x4 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49) (neg2 b56)

theorem d13604 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 13 ∨ v 5 ∨ v 362 ∨ v 254 ∨ v 96 ∨ ¬ v 14 ∨ v 153 ∨ v 328 ∨ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : ¬ v 3 := u4x2 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b14)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b6 : v 6 := u3x2 h.g54.c7277 (neg2 b363) (neg2 b199)
  have b189 : ¬ v 189 := u3x1 h.g54.c7275 (neg2 b363) b3
  have b11 : ¬ v 11 := u4x0 h.g0.c26 (neg2 b13) (neg2 b12) (neg2 b14)
  exact u8x8 (d10695 v h) b225 (neg2 b12) b11 b189 (neg2 b6) b5 b153 (neg2 b199)

theorem d13605 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 198 ∨ v 195 ∨ v 105 ∨ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  exact u4x4 (d13129 v h) (neg2 b196) (neg2 b106) (neg2 b74) b101

theorem d13606 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 362 ∨ v 254 ∨ v 96 ∨ ¬ v 14 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 4 ∨ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  have b13 : ¬ v 13 := u12x1 (d13604 v h) b95 b5 b362 b254 b96 (neg2 b14) b153 b328 b57 (neg2 b72) (neg2 b1)
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b23 : v 23 := u4x1 (d13174 v h) (neg2 b68) b13 (neg2 b74)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  exact u4x4 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18) (neg2 b23)

theorem d13607 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 11 ∨ ¬ v 5 ∨ v 362 ∨ v 254 ∨ v 96 ∨ v 328 ∨ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  exact u5x5 h.g54.c7290 (neg2 b72) b361 b362 b363 b364

theorem d13608 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 5 ∨ v 362 ∨ v 254 ∨ v 63 ∨ ¬ v 68 ∨ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b11 : v 11 := u4x0 (d7869 v h) b13 (neg2 b68) b2
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b95 : v 95 := u10x0 (d13607 v h) (neg2 b11) (neg2 b5) b362 b254 b96 b328 b57 (neg2 b72) (neg2 b1)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  have b86 : v 86 := u2x1 h.g27.c3615 (neg2 b178)
  have b74 : ¬ v 74 := u7x4 (d13180 v h) (neg2 b68) (neg2 b86) b13 b251 b249 b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u5x4 h.g21.c2959 b59 b61 b74 b63
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  exact u8x8 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)

theorem d13609 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 4 ∨ ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b68 : v 68 := u8x0 (d13599 v h) b59 (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b14 : v 14 := u8x0 (d13603 v h) b59 (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b5 : v 5 := u11x0 (d13606 v h) b362 b254 b96 (neg2 b14) (neg2 b68) b59 (neg2 b4) b57 (neg2 b72) (neg2 b1)
  have b13 : v 13 := u11x0 (d13608 v h) (neg2 b5) b362 b254 b63 (neg2 b68) b59 b57 b61 (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b3 : ¬ v 3 := u4x2 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b14)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u5x3 h.g33.c4148 b3 b122 b41 b57
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b256 : v 256 := u2x1 h.g54.c7282 (neg2 b364)
  have b225 : ¬ v 225 := u3x1 h.g54.c7283 (neg2 b364) b3
  have b34 : v 34 := u5x1 h.g34.c4423 b2 b153 (neg2 b194) b225
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b40 : ¬ v 40 := u4x1 h.g8.c685 (neg2 b34) (neg2 b58) (neg2 b64)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b23 : v 23 := u5x0 h.g43.c5972 b39 b163 b55 b63
  have b24 : v 24 := u3x2 h.g33.c4115 (neg2 b255) (neg2 b75)
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d13610 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u7x0 (d13609 v h) (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b256 : v 256 := u2x1 h.g54.c7282 (neg2 b364)
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b24 : v 24 := u3x2 h.g33.c4115 (neg2 b255) (neg2 b75)
  have b18 : ¬ v 18 := u4x0 h.g5.c489 (neg2 b24) (neg2 b58) (neg2 b64)
  have b19 : ¬ v 19 := u4x0 h.g5.c494 (neg2 b24) (neg2 b59) (neg2 b64)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b73 : ¬ v 73 := u3x1 h.g28.c3726 (neg2 b195) b19
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g8.c736 (neg2 b42) (neg2 b58) (neg2 b59)
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  exact u5x5 h.g18.c2257 b43 b73 b74 b47 b48

theorem d13611 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u7x0 (d13609 v h) (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b63 : v 63 := u8x0 (d13610 v h) (neg2 b5) (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13612 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u7x0 (d13609 v h) (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b5 : ¬ v 5 := u7x0 (d13611 v h) (neg2 b4) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b35 : v 35 := u5x2 (d8614 v h) (neg2 b51) (neg2 b59) b5 (neg2 b19)
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  have b230 : ¬ v 230 := u5x4 h.g35.c4517 b18 b34 (neg2 b158) b50
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b56 : ¬ v 56 := u4x1 h.g9.c774 (neg2 b51) (neg2 b59) (neg2 b64)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b48 : v 48 := u5x2 h.g44.c6178 b16 b122 b56 b230
  exact u4x4 h.g8.c746 (neg2 b43) (neg2 b48) (neg2 b59) (neg2 b64)

theorem d13613 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 198 ∨ v 162 ∨ v 127 ∨ v 195 ∨ v 159 ∨ v 234 ∨ ¬ v 64 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 231 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b51 : ¬ v 51 := u4x1 h.g9.c764 (neg2 b50) (neg2 b58) (neg2 b59)
  have b56 : ¬ v 56 := u4x1 h.g9.c769 (neg2 b50) (neg2 b58) (neg2 b64)
  have b160 : ¬ v 160 := u3x0 h.g26.c3505 (neg2 b90) b51
  have b163 : v 163 := u5x2 h.g44.c6241 b24 b127 b56 b235
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d13614 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 64 ∨ v 96 ∨ ¬ v 68 ∨ ¬ v 156 ∨ ¬ v 58 ∨ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b59 : ¬ v 59 := u12x0 (d13613 v h) b198 b162 b127 b195 b159 b234 (neg2 b64) (neg2 b18) (neg2 b58) b231 (neg2 b1)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b50 : ¬ v 50 := u4x0 h.g9.c769 (neg2 b56) (neg2 b58) (neg2 b64)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  exact u3x3 h.g25.c3480 (neg2 b156) (neg2 b91) b50

theorem d13620 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 11 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b230 : v 230 := u6x0 (d13390 v h) b194 b3 b12 (neg2 b11) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b364 : ¬ v 364 := u3x0 h.g54.c7284 (neg2 b230) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u3x3 h.g54.c7280 (neg2 b363) (neg2 b212) b12

theorem d13621 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 6 ∨ ¬ v 5 ∨ v 247 ∨ ¬ v 11 ∨ ¬ v 87 ∨ v 4 ∨ v 245 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b46 : v 46 := u3x2 h.g32.c4060 (neg2 b246) (neg2 b87)
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d13622 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : ¬ v 4 := u6x0 (d13612 v h) (neg2 b58) b57 b61 (neg2 b72) (neg2 b1)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b5 : v 5 := u8x0 (d13614 v h) (neg2 b64) b96 (neg2 b68) (neg2 b156) (neg2 b58) b57 (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d13620 v h) (neg2 b5) (neg2 b11) b4 (neg2 b72) (neg2 b1)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u9x0 (d13621 v h) b6 (neg2 b5) b247 (neg2 b11) (neg2 b87) b4 b245 (neg2 b1)
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b361 : ¬ v 361 := u3x0 h.g54.c7264 (neg2 b140) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b256 : v 256 := u2x1 h.g54.c7282 (neg2 b364)
  have b230 : ¬ v 230 := u3x1 h.g54.c7284 (neg2 b364) b4
  have b254 : v 254 := u4x2 h.g33.c4120 (neg2 b256) b253 b255
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b94 : v 94 := u2x1 h.g33.c4104 (neg2 b254)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  exact u2x2 h.g50.c6984 (neg2 b328) b212

theorem d13623 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 137 ∨ ¬ v 3 ∨ ¬ v 42 ∨ ¬ v 356 ∨ ¬ v 95 ∨ v 247 ∨ v 229 ∨ ¬ v 5 ∨ v 194 ∨ v 58 ∨ v 245 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b356 : v 356 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b212 : ¬ v 212 := u3x1 h.g53.c7222 (neg2 b356) b62
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b22 : v 22 := u3x2 h.g32.c4057 (neg2 b246) (neg2 b75)
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  exact u4x4 h.g5.c431 (neg2 b18) (neg2 b22) (neg2 b42) (neg2 b46)

theorem d13624 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 86 ∨ v 15 ∨ ¬ v 356 ∨ ¬ v 68 ∨ v 115 ∨ ¬ v 4 ∨ ¬ v 95 ∨ v 247 ∨ v 229 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 194 ∨ v 58 ∨ v 245 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b356 : v 356 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b11 : ¬ v 11 := u14x0 (d13623 v h) b137 (neg2 b3) (neg2 b42) (neg2 b356) (neg2 b95) b247 b229 (neg2 b5) b194 b58 b245 (neg2 b72) (neg2 b1)
  have b67 : ¬ v 67 := u4x0 (d7867 v h) b2 b11 b15
  have b71 : v 71 := u4x0 (d7863 v h) b2 b11 (neg2 b68)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b10 : v 10 := u5x1 h.g11.c1178 b6 (neg2 b70) (neg2 b71) (neg2 b72)
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d13625 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 5 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u5x0 (d13622 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b64 : v 64 := u5x4 h.g20.c2796 b57 b61 b66 (neg2 b95)
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b3 : ¬ v 3 := u17x0 (d13624 v h) (neg2 b86) b15 (neg2 b356) (neg2 b68) b115 (neg2 b4) (neg2 b95) b247 b229 (neg2 b5) (neg2 b34) b194 b58 b245 (neg2 b72) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b41 : v 41 := u5x2 (d13376 v h) b57 b3 b58 (neg2 b158)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d13626 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 13 ∨ v 250 ∨ v 249 ∨ ¬ v 72 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13627 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u5x0 (d13622 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b96 : v 96 := u6x0 (d13625 v h) (neg2 b5) b57 b61 (neg2 b72) (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b95 : ¬ v 95 := u5x3 h.g20.c2795 b57 b61 b66 (neg2 b96)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b252 : ¬ v 252 := u5x4 h.g43.c5821 b13 b39 b47 b189
  have b225 : v 225 := u5x4 h.g43.c5820 b13 b39 b47 b189
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b3 : v 3 := u3x2 h.g30.c3915 (neg2 b224) (neg2 b72)
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b321 : ¬ v 321 := u3x0 h.g50.c6932 (neg2 b216) b47
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  exact u4x4 h.g50.c6942 (neg2 b86) b320 b321 b322

theorem d13628 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 34 ∨ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b18 : ¬ v 18 := u4x3 (d10305 v h) (neg2 b19) (neg2 b34) b5
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  exact u5x5 h.g35.c4464 b18 b127 (neg2 b158) b50 b58

theorem d13629 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 19 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b58 : ¬ v 58 := u5x0 (d13622 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b5 : ¬ v 5 := u5x0 (d13627 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u3x3 h.g28.c3734 (neg2 b196) (neg2 b74) b19

theorem d13630 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 4 ∨ ¬ v 6 ∨ v 5 ∨ v 58 ∨ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b43 : v 43 := u3x2 h.g28.c3737 (neg2 b196) (neg2 b86)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d13631 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u5x0 (d13622 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b5 : ¬ v 5 := u5x0 (d13627 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b13 : v 13 := u6x0 (d13629 v h) b19 b57 b61 (neg2 b72) (neg2 b1)
  have b63 : v 63 := u8x0 (d13630 v h) (neg2 b4) (neg2 b6) b5 b58 b57 b61 (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b17 : v 17 := u2x1 (d8076 v h) (neg2 b337)
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b3 : ¬ v 3 := u4x0 h.g3.c253 (neg2 b4) (neg2 b33) (neg2 b34)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b10 : v 10 := u5x1 h.g10.c1091 b3 b66 b14 (neg2 b72)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b40 : v 40 := u5x4 h.g16.c1959 b35 (neg2 b81) b74 b39
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b50)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b56 : ¬ v 56 := u4x3 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50)
  have b67 : v 67 := u5x3 h.g19.c2468 b49 b53 b66 b56
  exact u3x3 h.g22.c3144 (neg2 b107) (neg2 b67) b5

theorem d13632 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b58 : ¬ v 58 := u5x0 (d13622 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b4 : ¬ v 4 := u5x0 (d13631 v h) b57 b61 (neg2 b72) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  exact u5x5 h.g20.c2792 b57 b61 b66 b67 (neg2 b96)

theorem d13637 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 10 ∨ v 273 ∨ v 5 ∨ ¬ v 15 ∨ v 11 ∨ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b16 : v 16 := u7x1 (d13484 v h) b273 b3 b4 (neg2 b15) b11 (neg2 b1)
  have b9 : v 9 := u8x0 (d13483 v h) b3 b4 b5 (neg2 b6) (neg2 b10) b11 (neg2 b1)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d13639 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 194 ∨ ¬ v 5 ∨ v 64 ∨ ¬ v 15 ∨ v 230 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b48 : v 48 := u5x2 h.g44.c6174 b16 b122 b194 b64
  exact u4x4 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43) (neg2 b48)

theorem d13641 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ ¬ v 10 ∨ v 3 ∨ ¬ v 15 ∨ v 11 ∨ v 4 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b41 : v 41 := u6x3 (d10281 v h) b4 b11 b273 b3 b2
  have b16 : v 16 := u7x1 (d13484 v h) b273 b3 b4 (neg2 b15) b11 (neg2 b1)
  have b5 : v 5 := u8x3 (d13637 v h) b3 (neg2 b10) b273 (neg2 b15) b11 b4 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b6 : ¬ v 6 := u4x2 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b16)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13642 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 96 ∨ v 4 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b62 : v 62 := u5x2 h.g21.c2891 b58 b61 b71 (neg2 b96)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b10 : v 10 := u5x2 (d13264 v h) (neg2 b72) b4 b3 b2
  have b273 : v 273 := u8x0 (d13641 v h) (neg2 b10) b3 (neg2 b15) b11 b4 (neg2 b57) (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b194 : ¬ v 194 := u3x1 h.g56.c7450 (neg2 b384) b58
  have b48 : v 48 := u5x2 h.g44.c6175 b16 b122 (neg2 b220) b230
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  exact u4x4 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41) (neg2 b48)

theorem d13643 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 4 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b62 : v 62 := u5x2 h.g21.c2891 b58 b61 b71 (neg2 b96)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b3 : v 3 := u7x0 (d13642 v h) (neg2 b96) b4 b58 b61 (neg2 b72) (neg2 b1)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b210 : v 210 := u4x2 h.g30.c3838 (neg2 b212) b209 b211
  have b41 : ¬ v 41 := u4x0 h.g8.c733 (neg2 b46) (neg2 b57) (neg2 b62)
  have b22 : v 22 := u3x2 h.g29.c3825 (neg2 b210) (neg2 b75)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b17 : ¬ v 17 := u4x0 h.g5.c481 (neg2 b22) (neg2 b57) (neg2 b62)
  have b21 : ¬ v 21 := u4x0 h.g5.c443 (neg2 b22) (neg2 b45) (neg2 b46)
  exact u5x5 h.g12.c1328 b17 b21 b66 b67 b68

theorem d13644 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 9 ∨ v 194 ∨ v 64 ∨ ¬ v 15 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b48 : v 48 := u5x2 h.g44.c6174 b16 b122 b194 b64
  have b45 : v 45 := u5x2 h.g40.c5199 b10 b122 b194 b61
  exact u4x4 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45) (neg2 b48)

theorem d13645 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 276 ∨ v 247 ∨ v 230 ∨ v 246 ∨ v 4 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b3 : ¬ v 3 := u7x0 (d13644 v h) (neg2 b9) b194 b64 (neg2 b15) b61 (neg2 b1)
  have b10 : v 10 := u5x2 (d13264 v h) (neg2 b72) b4 b3 b2
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6174 b16 b122 b48 b194 b64

theorem d13646 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 9 ∨ v 194 ∨ ¬ v 11 ∨ v 230 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b10 : v 10 := u5x2 (d13264 v h) (neg2 b72) b4 b3 b2
  have b12 : v 12 := u6x3 (d13390 v h) b230 b194 b3 (neg2 b11) (neg2 b1)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d13647 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b96 : ¬ v 96 := u6x0 (d13643 v h) b4 b58 b61 (neg2 b72) (neg2 b1)
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b11 : v 11 := u9x0 (d13645 v h) b276 b247 b230 b246 b4 b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2892 b58 b61 b62 b71
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b220 : v 220 := u2x1 h.g54.c7274 (neg2 b363)
  have b194 : ¬ v 194 := u3x1 h.g54.c7276 (neg2 b363) b4
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b3 : v 3 := u8x0 (d13646 v h) (neg2 b9) b194 (neg2 b11) b230 b4 (neg2 b72) (neg2 b1)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b45 : v 45 := u5x2 h.g40.c5199 b10 b122 b194 b61
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d13648 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 230 ∨ v 194 ∨ ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u7x3 (d10463 v h) (neg2 b11) b194 b230 (neg2 b5) (neg2 b3) (neg2 b1)
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d13649 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 45 ∨ v 194 ∨ v 243 ∨ ¬ v 3 ∨ ¬ v 11 ∨ v 58 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d13648 v h) b230 b194 (neg2 b3) (neg2 b11) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b21 : v 21 := u3x2 h.g32.c4032 (neg2 b242) (neg2 b75)
  have b64 : v 64 := u5x4 h.g21.c2895 b58 b61 b62 (neg2 b95)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b24 : ¬ v 24 := u4x1 h.g5.c445 (neg2 b21) (neg2 b45) (neg2 b48)
  exact u3x3 h.g30.c3883 (neg2 b219) (neg2 b75) b24

theorem d13650 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 243 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 11 ∨ v 58 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b45 : v 45 := u5x2 h.g40.c5199 b10 b122 b194 b61
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b230 : v 230 := u10x0 (d13649 v h) (neg2 b45) b194 b243 (neg2 b3) (neg2 b11) b58 (neg2 b57) b61 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13651 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 194 ∨ v 58 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d13652 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 33 ∨ v 356 ∨ v 359 ∨ v 135 ∨ v 10 ∨ ¬ v 3 ∨ v 62 ∨ v 58 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b21 : v 21 := u3x2 h.g24.c3336 (neg2 b134) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g24.c3335 (neg2 b134) b10
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b64 : v 64 := u5x4 h.g21.c2892 b58 b61 b62 b71
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b24 : v 24 := u3x2 h.g30.c3883 (neg2 b219) (neg2 b75)
  have b40 : v 40 := u3x2 h.g30.c3885 (neg2 b219) (neg2 b83)
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b37 : ¬ v 37 := u4x2 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b40)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13653 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 3 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b194 : v 194 := u9x0 (d13650 v h) b243 b10 (neg2 b3) (neg2 b11) b58 (neg2 b57) b61 (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b136 : ¬ v 136 := u12x0 (d13652 v h) b33 b356 b359 b135 b10 (neg2 b3) b62 b58 (neg2 b57) b61 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b64 : v 64 := u5x4 h.g21.c2895 b58 b61 b62 (neg2 b95)
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  exact u3x3 h.g48.c6817 (neg2 b307) (neg2 b220) b16

theorem d13654 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 244 ∨ v 33 ∨ v 37 ∨ v 359 ∨ v 9 ∨ v 62 ∨ v 58 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b360 : ¬ v 360 := u3x0 h.g53.c7254 (neg2 b244) b9
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b96 : ¬ v 96 := u5x4 h.g21.c2894 b58 b61 b62 (neg2 b95)
  have b64 : v 64 := u5x4 h.g21.c2895 b58 b61 b62 (neg2 b95)
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d13655 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 10 ∨ ¬ v 3 ∨ v 62 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b95 : ¬ v 95 := u11x0 (d13654 v h) (neg2 b244) b33 b37 b359 b9 b62 b58 (neg2 b57) b61 (neg2 b1)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b63 : v 63 := u5x3 h.g21.c2897 b58 b61 b62 (neg2 b96)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  exact u6x6 (d13626 v h) b14 b13 b250 b249 (neg2 b72) (neg2 b70)

theorem d13657 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 46 ∨ ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13658 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 3 ∨ v 250 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  exact u6x6 (d13626 v h) b14 b13 b250 b249 (neg2 b72) (neg2 b70)

theorem d13659 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b10 : v 10 := u7x0 (d13653 v h) (neg2 b3) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b194 : ¬ v 194 := u8x0 (d13655 v h) (neg2 b10) (neg2 b3) b62 b58 b61 (neg2 b72) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b5 : ¬ v 5 := u6x0 (d13657 v h) (neg2 b46) (neg2 b3) (neg2 b11) (neg2 b57) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7254 (neg2 b244) b9
  have b63 : ¬ v 63 := u6x0 (d13658 v h) (neg2 b3) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b96 : ¬ v 96 := u5x4 h.g21.c2897 b58 b61 b62 b63
  have b64 : v 64 := u5x4 h.g21.c2898 b58 b61 b62 b63
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b45 : ¬ v 45 := u10x1 (d13649 v h) b230 b194 b243 (neg2 b3) (neg2 b11) b58 (neg2 b57) b61 (neg2 b1)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b68 : v 68 := u5x4 h.g17.c2141 b41 b45 b66 b67
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d13660 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 5 ∨ v 194 ∨ v 357 ∨ v 229 ∨ v 3 ∨ v 62 ∨ ¬ v 11 ∨ v 227 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b230 : v 230 := u6x0 (d13390 v h) b194 b3 b12 (neg2 b11) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b67 : ¬ v 67 := u3x1 h.g31.c3939 (neg2 b228) b2
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d13662 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 12 ∨ v 359 ∨ v 275 ∨ v 357 ∨ v 229 ∨ v 3 ∨ ¬ v 11 ∨ v 227 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b67 : ¬ v 67 := u3x1 h.g31.c3939 (neg2 b228) b2
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d13663 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 41 ∨ ¬ v 12 ∨ v 194 ∨ ¬ v 11 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5199 b10 b122 b45 b194 b61

theorem d13664 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 194 ∨ ¬ v 64 ∨ v 96 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b3 : ¬ v 3 := u6x0 (d13659 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b12 : v 12 := u10x0 (d13660 v h) b5 b194 b357 b229 b3 b62 (neg2 b11) b227 (neg2 b1)
  have b230 : ¬ v 230 := u10x0 (d13662 v h) (neg2 b12) b359 b275 b357 b229 b3 (neg2 b11) b227 b2
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b9 : ¬ v 9 := u7x0 (d13663 v h) (neg2 b41) (neg2 b12) b194 (neg2 b11) b61 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b21 : v 21 := u3x2 h.g32.c4032 (neg2 b242) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b21)
  have b18 : ¬ v 18 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b21)
  have b24 : ¬ v 24 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b21)
  exact u5x5 h.g12.c1378 b18 b69 b22 (neg2 b75) b24

theorem d13665 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 76 ∨ ¬ v 5 ∨ v 194 ∨ v 229 ∨ v 3 ∨ ¬ v 11 ∨ ¬ v 4 ∨ v 227 ∨ v 355 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b230 : v 230 := u5x4 h.g33.c4140 b3 b122 b41 b194
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : ¬ v 73 := u10x3 (d13111 v h) (neg2 b95) (neg2 b18) b22 b355 (neg2 b76) b356 (neg2 b57) b112 (neg2 b1)
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d13666 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 63 ∨ v 96 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2898 b58 b61 b62 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b3 : ¬ v 3 := u6x0 (d13659 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u9x0 (d13664 v h) b194 (neg2 b64) b96 (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b76 : v 76 := u5x4 h.g21.c2977 b59 b61 b62 b63
  have b12 : ¬ v 12 := u12x0 (d13665 v h) (neg2 b76) (neg2 b5) b194 b229 b3 (neg2 b11) (neg2 b4) b227 b355 (neg2 b57) (neg2 b1)
  have b230 : v 230 := u6x0 (d13390 v h) b194 b3 b12 (neg2 b11) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g31.c3939 (neg2 b228) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b136 : ¬ v 136 := u3x1 h.g53.c7205 (neg2 b354) b61
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b208 : ¬ v 208 := u5x3 h.g40.c5281 b21 b127 b45 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13667 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 12 ∨ ¬ v 18 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 5 ∨ v 230 ∨ ¬ v 34 ∨ v 15 ∨ v 3 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b24 : ¬ v 24 := u4x1 h.g4.c405 (neg2 b18) (neg2 b34) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  exact u9x9 (d13121 v h) b16 b218 (neg2 b6) b255 (neg2 b5) b15 (neg2 b76) (neg2 b11) (neg2 b1)

end Cached8101.EightSquare
