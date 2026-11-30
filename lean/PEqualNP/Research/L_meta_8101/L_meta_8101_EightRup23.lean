import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup22

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14928 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 199 ∨ v 36 ∨ ¬ v 7 ∨ ¬ v 41 ∨ ¬ v 168 ∨ v 204 ∨ v 34 ∨ v 80 ∨ ¬ v 3 ∨ v 288 ∨ v 316 ∨ v 372 ∨ v 344 ∨ v 269 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b278 : ¬ v 278 := u3x0 h.g46.c6574 (neg2 b168) b8
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b42 : v 42 := u5x2 h.g36.c4600 b26 b34 b204 b240
  have b194 : ¬ v 194 := u11x0 (d9247 v h) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b230 : v 230 := u5x4 h.g39.c5007 b8 b36 b44 b194
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b163 : v 163 := u5x2 h.g35.c4475 b18 (neg2 b122) b199 (neg2 b230)
  have b312 : ¬ v 312 := u3x0 h.g49.c6853 (neg2 b230) b18
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b101 : ¬ v 101 := u14x0 (d14927 v h) b310 b312 b280 b309 b18 (neg2 b27) b240 b277 b132 b278 (neg2 b41) (neg2 b3) (neg2 b6)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u8x8 (d12602 v h) (neg2 b17) (neg2 b41) (neg2 b20) b80 (neg2 b3) (neg2 b70) b78 b77

theorem d14929 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 36 ∨ v 8 ∨ ¬ v 168 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b289 : ¬ v 289 := u3x0 h.g47.c6665 (neg2 b168) b36
  have b194 : v 194 := u5x3 h.g39.c4999 b8 b36 (neg2 b168) (neg2 b240)
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b291 : ¬ v 291 := u3x0 h.g47.c6681 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  have b290 : ¬ v 290 := u3x0 h.g47.c6671 (neg2 b194) b34
  have b81 : v 81 := u9x4 (d8894 v h) (neg2 b168) b374 b346 b318 b375 b347 b319 b36
  exact u4x4 h.g47.c6685 (neg2 b81) b289 b290 b291

theorem d14930 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 7 ∨ ¬ v 41 ∨ ¬ v 168 ∨ v 204 ∨ v 34 ∨ v 80 ∨ ¬ v 3 ∨ v 288 ∨ v 316 ∨ v 372 ∨ v 344 ∨ v 269 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b240 : ¬ v 240 := u5x0 (d14929 v h) b36 b8 (neg2 b168) b34
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b199 : v 199 := u19x1 (d14928 v h) b240 b36 (neg2 b7) (neg2 b41) (neg2 b168) b204 b34 b80 (neg2 b3) b288 b316 b372 b344 b269 b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b42 : v 42 := u5x2 h.g36.c4600 b26 b34 b204 b240
  have b194 : ¬ v 194 := u11x0 (d9247 v h) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b60 : v 60 := u5x4 h.g39.c5000 b8 b36 (neg2 b168) b194
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  exact u6x6 (d8923 v h) b59 b57 b58 (neg2 b199) (neg2 b163) b265

theorem d14932 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 240 ∨ v 132 ∨ ¬ v 41 ∨ v 204 ∨ ¬ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b31 : ¬ v 31 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b27)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g43.c6009 b31 b132 b47 b204 b240

theorem d14933 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 132 ∨ v 8 ∨ ¬ v 41 ∨ v 204 ∨ v 80 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b14 : ¬ v 14 := u7x0 (d14932 v h) b240 b132 (neg2 b41) b204 (neg2 b3) (neg2 b6)
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d14934 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 23 ∨ v 47 ∨ ¬ v 41 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d14935 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 189 ∨ v 8 ∨ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b153 : ¬ v 153 := u4x2 (d8030 v h) b25 b204 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b78 : v 78 := u7x0 (d14934 v h) b23 b47 (neg2 b41) b80 b77 (neg2 b17)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g42.c5804 b13 b39 b153 b189 b63

theorem d14936 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 46 ∨ v 22 ∨ ¬ v 41 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b20 : v 20 := u5x0 h.g13.c1454 b77 b22 b79 b80
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d14937 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 79 ∨ v 46 ∨ ¬ v 12 ∨ ¬ v 7 ∨ ¬ v 270 ∨ ¬ v 168 ∨ v 204 ∨ v 344 ∨ v 341 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b176 : ¬ v 176 := u3x1 h.g45.c6509 (neg2 b270) b30
  have b248 : ¬ v 248 := u5x4 h.g42.c5685 b30 b132 b46 b204
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  exact u3x3 h.g52.c7114 (neg2 b343) (neg2 b212) b30

theorem d14938 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 199 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 270 ∨ ¬ v 41 ∨ ¬ v 168 ∨ v 204 ∨ v 34 ∨ v 80 ∨ ¬ v 3 ∨ v 316 ∨ v 344 ∨ v 341 ∨ v 313 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b79 : v 79 := u7x0 (d14936 v h) b46 b22 (neg2 b41) b80 b77 (neg2 b17)
  have b27 : ¬ v 27 := u12x0 (d14937 v h) (neg2 b79) b46 (neg2 b12) (neg2 b7) (neg2 b270) (neg2 b168) b204 b344 b341 (neg2 b5) (neg2 b6)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b235 : ¬ v 235 := u5x4 h.g37.c4791 b27 b132 b43 b204
  have b163 : ¬ v 163 := u3x1 h.g45.c6507 (neg2 b270) b27
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  have b38 : v 38 := u5x1 h.g42.c5657 b22 b46 b199 b235
  have b18 : v 18 := u5x0 h.g35.c4474 (neg2 b122) b163 b199 b235
  have b30 : v 30 := u5x0 h.g42.c5686 b132 b46 b204 b62
  have b63 : v 63 := u5x3 h.g21.c3004 b60 b77 b62 b80
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b26 : v 26 := u5x0 h.g36.c4602 b34 b42 b204 b58
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b31 : ¬ v 31 := u4x3 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b26)
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b315 : v 315 := u5x3 h.g49.c6892 (neg2 b78) b313 b314 b316
  have b216 : ¬ v 216 := u3x1 h.g49.c6882 (neg2 b315) b31
  exact u2x2 h.g52.c7108 (neg2 b343) b216

theorem d14939 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 8 ∨ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b189 : v 189 := u8x1 (d14935 v h) b12 b8 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b274 : v 274 := u4x3 (d7787 v h) b1 b276 (neg2 b189)
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  exact u2x2 h.g52.c7100 (neg2 b342) b180

theorem d14940 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 204 ∨ v 34 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b288 : ¬ v 288 := u3x0 h.g47.c6653 (neg2 b225) b25
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b36 : v 36 := u17x0 (d14930 v h) (neg2 b7) (neg2 b41) (neg2 b168) b204 b34 b80 (neg2 b3) b288 b316 b372 b344 b269 b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b12 : v 12 := u7x0 (d14939 v h) b8 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b199 : v 199 := u19x1 (d14938 v h) (neg2 b12) (neg2 b36) (neg2 b7) (neg2 b270) (neg2 b41) (neg2 b168) b204 b34 b80 (neg2 b3) b316 b344 b341 b313 b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b79 : v 79 := u7x0 (d14936 v h) b46 b22 (neg2 b41) b80 b77 (neg2 b17)
  have b27 : ¬ v 27 := u12x0 (d14937 v h) (neg2 b79) b46 (neg2 b12) (neg2 b7) (neg2 b270) (neg2 b168) b204 b344 b341 (neg2 b5) (neg2 b6)
  have b59 : v 59 := u5x4 h.g37.c4795 b27 b132 b43 (neg2 b199)
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b265 : v 265 := u5x3 (d12977 v h) b267 b271 b269 b27
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b18 : v 18 := u3x2 h.g45.c6465 (neg2 b265) (neg2 b122)
  have b28 : v 28 := u3x2 h.g52.c7104 (neg2 b342) (neg2 b168)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x2 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b28)
  exact u5x5 h.g36.c4602 b26 b34 b42 b204 b58

theorem d14941 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 7 ∨ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b153 : ¬ v 153 := u4x2 (d8030 v h) b25 b204 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b12 : v 12 := u7x0 (d14939 v h) b8 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b240 : v 240 := u9x0 (d14933 v h) b132 b8 (neg2 b41) b204 b80 (neg2 b3) b77 (neg2 b6)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b79 : v 79 := u4x2 (d7916 v h) b80 b7 b11
  have b13 : v 13 := u4x1 (d7922 v h) b80 b7 b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b314 : v 314 := u5x2 h.g49.c6892 (neg2 b78) b313 b315 b316
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b176 : v 176 := u2x1 h.g49.c6868 (neg2 b314)
  have b28 : v 28 := u3x2 h.g49.c6872 (neg2 b314) (neg2 b168)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b30 : v 30 := u3x2 h.g45.c6509 (neg2 b270) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g6.c524 (neg2 b28) (neg2 b30) (neg2 b36)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b62 : v 62 := u5x4 h.g41.c5497 b11 b38 b46 b189
  exact u4x4 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57) (neg2 b62)

theorem d14942 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 265 ∨ v 240 ∨ ¬ v 270 ∨ ¬ v 41 ∨ v 204 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b42 : v 42 := u5x2 h.g36.c4600 b26 b34 b204 b240
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u3x3 h.g45.c6465 (neg2 b265) (neg2 b122) b18

theorem d14943 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 12 ∨ v 14 ∨ v 20 ∨ v 189 ∨ v 274 ∨ ¬ v 41 ∨ v 153 ∨ v 34 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g34.c4421 b2 b34 b153 b189
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  exact u5x5 h.g13.c1460 b20 b77 b22 b23 b80

theorem d14944 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 240 ∨ v 266 ∨ ¬ v 270 ∨ ¬ v 41 ∨ v 204 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b265 : ¬ v 265 := u8x1 (d14942 v h) b26 b240 (neg2 b270) (neg2 b41) b204 b34 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d14945 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 266 ∨ v 20 ∨ v 189 ∨ v 274 ∨ v 132 ∨ ¬ v 270 ∨ ¬ v 41 ∨ v 153 ∨ v 204 ∨ v 34 ∨ v 80 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b14 : ¬ v 14 := u7x0 (d14932 v h) b240 b132 (neg2 b41) b204 (neg2 b3) (neg2 b6)
  have b26 : v 26 := u8x0 (d14944 v h) b240 b266 (neg2 b270) (neg2 b41) b204 b34 (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g34.c4421 b2 b34 b153 b189
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b12 : v 12 := u12x1 (d14943 v h) b2 b14 b20 b189 b274 (neg2 b41) b153 b34 b80 b77 (neg2 b17)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  exact u5x5 h.g13.c1460 b20 b77 b22 b23 b80

theorem d14946 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 18 ∨ v 342 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 275 ∨ v 80 ∨ v 344 ∨ v 341 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u5x3 h.g13.c1454 b20 b77 b22 b80
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  exact u3x3 h.g46.c6551 (neg2 b275) (neg2 b216) b13

theorem d14947 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 265 ∨ ¬ v 2 ∨ v 12 ∨ v 204 ∨ v 34 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u7x0 (d14940 v h) b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u7x0 (d14941 v h) b7 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b153 : ¬ v 153 := u4x2 (d8030 v h) b25 b204 (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b240 : v 240 := u17x0 (d14945 v h) b266 b20 b189 b274 b132 (neg2 b270) (neg2 b41) b153 b204 b34 b80 (neg2 b3) b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b288 : ¬ v 288 := u3x0 h.g47.c6653 (neg2 b225) b25
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b18 : v 18 := u3x2 h.g45.c6465 (neg2 b265) (neg2 b122)
  have b194 : ¬ v 194 := u11x0 (d9247 v h) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b230 : ¬ v 230 := u5x4 h.g36.c4601 b26 b34 b42 b204
  have b58 : v 58 := u5x4 h.g36.c4602 b26 b34 b42 b204
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b22 : v 22 := u10x0 (d14946 v h) (neg2 b18) b342 (neg2 b2) b20 (neg2 b275) b80 b344 b341 b77
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b62 : ¬ v 62 := u4x3 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b58)
  have b79 : v 79 := u4x2 (d7916 v h) b80 b7 b11
  have b67 : ¬ v 67 := u4x2 (d7919 v h) b80 b7 b11
  have b30 : v 30 := u5x0 h.g42.c5686 b132 b46 b204 b62
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b29 : v 29 := u3x2 h.g52.c7113 (neg2 b343) (neg2 b208)
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d14948 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 26 ∨ ¬ v 18 ∨ ¬ v 79 ∨ v 309 ∨ v 365 ∨ v 337 ∨ v 281 ∨ ¬ v 2 ∨ v 35 ∨ v 33 ∨ ¬ v 36 ∨ ¬ v 240 ∨ v 20 ∨ ¬ v 275 ∨ v 302 ∨ v 330 ∨ v 358 ∨ ¬ v 168 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b303 : ¬ v 303 := u3x0 h.g48.c6782 (neg2 b208) b9
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b21 : ¬ v 21 := u4x1 h.g4.c374 (neg2 b18) (neg2 b26) (neg2 b29)
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b311 : ¬ v 311 := u3x0 h.g49.c6848 (neg2 b208) b21
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b283 : v 283 := u15x10 (d10170 v h) (neg2 b240) b366 b338 b282 b365 b337 b309 b281 b310 b35 b367 b311 b339 b20
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  have b23 : v 23 := u3x2 h.g47.c6617 (neg2 b283) (neg2 b216)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d14949 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 2 ∨ v 12 ∨ v 204 ∨ v 34 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b7 : ¬ v 7 := u7x0 (d14940 v h) b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u7x0 (d14941 v h) b7 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b153 : ¬ v 153 := u4x2 (d8030 v h) b25 b204 (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b240 : v 240 := u17x0 (d14945 v h) b266 b20 b189 b274 b132 (neg2 b270) (neg2 b41) b153 b204 b34 b80 (neg2 b3) b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b302 : ¬ v 302 := u3x0 h.g48.c6773 (neg2 b168) b7
  have b330 : ¬ v 330 := u3x0 h.g51.c7005 (neg2 b168) b7
  have b358 : ¬ v 358 := u3x0 h.g53.c7237 (neg2 b168) b7
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u5x1 h.g39.c5026 b20 (neg2 b168) b199 (neg2 b240)
  have b265 : v 265 := u5x2 (d10668 v h) b267 b20 b269 b271
  have b382 : ¬ v 382 := u4x0 (d10789 v h) (neg2 b127) (neg2 b6) (neg2 b3)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b27 : ¬ v 27 := u10x0 (d14947 v h) (neg2 b265) (neg2 b2) b12 b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b235 : ¬ v 235 := u5x4 h.g37.c4791 b27 b132 b43 b204
  have b163 : ¬ v 163 := u3x1 h.g45.c6507 (neg2 b270) b27
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b79 : v 79 := u7x2 (d14861 v h) (neg2 b59) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b18 : v 18 := u5x0 h.g35.c4501 b34 b163 b199 b235
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : v 26 := u5x0 h.g36.c4602 b34 b42 b204 b58
  have b9 : v 9 := u21x0 (d14948 v h) (neg2 b26) (neg2 b18) (neg2 b79) b309 b365 b337 b281 (neg2 b2) b35 b33 (neg2 b36) (neg2 b240) b20 (neg2 b275) b302 b330 b358 (neg2 b168) b25 (neg2 b225)
  have b61 : ¬ v 61 := u4x3 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b59)
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d14950 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 35 ∨ v 33 ∨ v 294 ∨ v 350 ∨ v 378 ∨ v 322 ∨ v 20 ∨ v 43 ∨ ¬ v 41 ∨ v 271 ∨ v 34 ∨ v 269 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b158 : ¬ v 158 := u7x1 (d14630 v h) b34 b346 b318 b374 b33 (neg2 b225)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b265 : v 265 := u5x2 (d10668 v h) b267 b20 b269 b271
  have b18 : v 18 := u3x2 h.g45.c6465 (neg2 b265) (neg2 b122)
  have b42 : v 42 := u8x7 (d9260 v h) (neg2 b122) b294 b378 b322 b350 (neg2 b199) b43
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d14951 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 204 ∨ v 34 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b7 : ¬ v 7 := u7x0 (d14940 v h) b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u7x0 (d14941 v h) b7 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b153 : ¬ v 153 := u4x2 (d8030 v h) b25 b204 (neg2 b225)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b240 : v 240 := u17x0 (d14945 v h) b266 b20 b189 b274 b132 (neg2 b270) (neg2 b41) b153 b204 b34 b80 (neg2 b3) b77 (neg2 b5) (neg2 b6) (neg2 b17)
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b294 : ¬ v 294 := u3x0 h.g47.c6706 (neg2 b240) b44
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b199 : ¬ v 199 := u14x0 (d14950 v h) b35 b33 b294 b350 b378 b322 b20 b43 (neg2 b41) b271 b34 b269 (neg2 b225)
  have b2 : ¬ v 2 := u9x1 (d14949 v h) b199 b12 b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g34.c4421 b2 b34 b153 b189
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b14 : v 14 := u12x2 (d14943 v h) b2 b12 b20 b189 b274 (neg2 b41) b153 b34 b80 b77 (neg2 b17)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  exact u5x5 h.g13.c1460 b20 b77 b22 b23 b80

theorem d14952 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 34 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b7 : ¬ v 7 := u7x0 (d14940 v h) b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u7x0 (d14941 v h) b7 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b12 : v 12 := u7x0 (d14951 v h) b204 b34 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b47 : v 47 := u5x3 h.g18.c2354 b44 b77 b46 b80
  exact u4x4 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41) (neg2 b47)

theorem d14953 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 189 ∨ v 8 ∨ ¬ v 41 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b78 : v 78 := u7x0 (d14934 v h) b23 b47 (neg2 b41) b80 b77 (neg2 b17)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g43.c5822 b13 b39 b47 b189 b63

theorem d14954 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 54 ∨ v 46 ∨ ¬ v 49 ∨ ¬ v 41 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b52 : v 52 := u5x0 h.g20.c2679 b77 b54 b55 b80
  exact u4x4 h.g8.c703 (neg2 b41) (neg2 b44) (neg2 b49) (neg2 b52)

theorem d14955 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 8 ∨ ¬ v 41 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b189 : ¬ v 189 := u4x2 (d8024 v h) b168 b25 (neg2 b225)
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b12 : v 12 := u8x0 (d14953 v h) b189 b8 (neg2 b41) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b23 : ¬ v 23 := u8x0 (d14954 v h) b54 b46 (neg2 b49) (neg2 b41) b80 b77 (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1460 b77 b22 b23 b80
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b47 : v 47 := u5x3 h.g18.c2354 b44 b77 b46 b80
  have b55 : v 55 := u5x3 h.g20.c2679 b52 b77 b54 b80
  exact u4x4 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49) (neg2 b55)

theorem d14957 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 7 ∨ ¬ v 122 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 288 ∨ v 316 ∨ v 372 ∨ v 344 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  exact u14x14 (d9091 v h) (neg2 b122) b316 b288 b372 b344 b287 b371 b343 b315 b370 b314 b286 b342 b26

theorem d14958 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 132 ∨ ¬ v 122 ∨ ¬ v 168 ∨ v 43 ∨ v 51 ∨ ¬ v 204 ∨ ¬ v 3 ∨ v 288 ∨ v 316 ∨ v 372 ∨ v 344 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : ¬ v 27 := u10x0 (d14957 v h) (neg2 b7) (neg2 b122) (neg2 b168) (neg2 b204) b288 b316 b372 b344 (neg2 b5)
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d14959 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 41 ∨ ¬ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b51 : ¬ v 51 := u6x0 (d14901 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b288 : ¬ v 288 := u3x0 h.g47.c6653 (neg2 b225) b25
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b168 : v 168 := u7x0 (d14955 v h) b8 (neg2 b41) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b7 : ¬ v 7 := u14x0 (d14958 v h) b132 (neg2 b122) (neg2 b168) b43 b51 (neg2 b204) (neg2 b3) b288 b316 b372 b344 (neg2 b5) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d14960 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 271 ∨ ¬ v 49 ∨ v 168 ∨ ¬ v 172 ∨ v 153 ∨ v 7 ∨ v 44 ∨ ¬ v 8 ∨ v 43 ∨ v 51 ∨ ¬ v 204 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  have b27 : ¬ v 27 := u13x7 (d14902 v h) b266 b267 (neg2 b271) (neg2 b49) b168 (neg2 b172) b44 (neg2 b204) b43 b132 (neg2 b3) (neg2 b6)
  have b240 : v 240 := u5x4 h.g37.c4796 b27 b132 b43 b51
  have b235 : ¬ v 235 := u5x4 h.g37.c4797 b27 b132 b43 b51
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b37 : v 37 := u5x1 h.g41.c5329 b21 (neg2 b172) b53 b235
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d14961 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 194 ∨ v 26 ∨ v 12 ∨ v 366 ∨ v 282 ∨ v 338 ∨ v 310 ∨ v 337 ∨ ¬ v 266 ∨ v 10 ∨ ¬ v 49 ∨ v 168 ∨ ¬ v 172 ∨ v 132 ∨ v 311 ∨ v 283 ∨ v 367 ∨ v 339 ∨ v 44 ∨ v 20 ∨ ¬ v 41 ∨ v 51 ∨ v 80 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b21 : v 21 := u3x2 h.g45.c6475 (neg2 b266) (neg2 b172)
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b50 : v 50 := u5x3 h.g35.c4534 b26 b132 b168 b240
  have b29 : v 29 := u5x0 h.g41.c5356 b132 (neg2 b172) b53 b240
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b230 : ¬ v 230 := u15x0 (d9130 v h) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5242 b10 (neg2 b172) b194 b230
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  exact u5x5 h.g18.c2354 b44 b77 b46 b47 b80

theorem d14962 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 320 ∨ v 292 ∨ v 348 ∨ v 44 ∨ v 20 ∨ v 43 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : v 127 := u5x1 h.g39.c5038 b20 b44 (neg2 b204) (neg2 b240)
  have b376 : v 376 := u7x4 (d9105 v h) b44 (neg2 b204) b320 b348 b292 (neg2 b240)
  exact u3x3 h.g55.c7385 (neg2 b376) (neg2 b127) b43

theorem d14963 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 366 ∨ v 282 ∨ v 338 ∨ v 310 ∨ v 348 ∨ v 337 ∨ v 10 ∨ ¬ v 271 ∨ ¬ v 49 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 172 ∨ v 132 ∨ v 44 ∨ v 20 ∨ v 43 ∨ ¬ v 41 ∨ v 51 ∨ ¬ v 204 ∨ v 80 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inl z))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b240 : ¬ v 240 := u8x0 (d14962 v h) b320 b292 b348 b44 b20 b43 (neg2 b204)
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  exact u26x26 (d14961 v h) b240 b194 b26 b12 b366 b282 b338 b310 b337 (neg2 b266) b10 (neg2 b49) b168 (neg2 b172) b132 b311 b283 b367 b339 b44 b20 (neg2 b41) b51 b80 b77 (neg2 b17)

theorem d14964 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b51 : ¬ v 51 := u6x0 (d14901 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b8 : v 8 := u7x0 (d14959 v h) (neg2 b41) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b153 : ¬ v 153 := u4x1 (d8590 v h) b1 b276 b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b10 : ¬ v 10 := u15x0 (d14960 v h) (neg2 b271) (neg2 b49) b168 (neg2 b172) b153 b7 b44 (neg2 b8) b43 b51 (neg2 b204) (neg2 b3) (neg2 b6) (neg2 b17)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b144 : ¬ v 144 := u4x0 (d14904 v h) (neg2 b261) (neg2 b5) (neg2 b6)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b12 : v 12 := u24x0 (d14963 v h) b366 b282 b338 b310 b348 b337 b10 (neg2 b271) (neg2 b49) b168 (neg2 b2) (neg2 b172) b132 b44 b20 b43 (neg2 b41) b51 (neg2 b204) b80 b77 (neg2 b5) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  exact u8x8 (d14954 v h) (neg2 b23) b54 b46 (neg2 b49) (neg2 b41) b80 b77 (neg2 b17)

theorem d14965 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 13 ∨ v 151 ∨ v 223 ∨ v 115 ∨ ¬ v 14 ∨ v 41 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g43.c5810 b13 b39 b153 b55 b63

theorem d14966 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 8 ∨ v 41 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b78 : ¬ v 78 := u10x0 (d14965 v h) b13 b151 b223 b115 (neg2 b14) b41 (neg2 b3) b25 (neg2 b225)
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d14967 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 12 ∨ v 8 ∨ ¬ v 49 ∨ v 80 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b79 : v 79 := u5x3 h.g13.c1454 b20 b77 b22 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b52 : v 52 := u5x0 h.g20.c2679 b77 b54 b55 b80
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b60 : v 60 := u8x1 (d10921 v h) b80 b20 b62 (neg2 b57) b77 b22 (neg2 b17)
  exact u4x4 h.g9.c759 (neg2 b49) (neg2 b52) (neg2 b57) (neg2 b60)

theorem d14968 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 41 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : v 12 := u7x0 (d14966 v h) b8 b41 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b20 : v 20 := u8x0 (d14967 v h) (neg2 b12) b8 (neg2 b49) b80 (neg2 b3) b25 (neg2 b225)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b55 : v 55 := u5x3 h.g20.c2679 b52 b77 b54 b80
  have b79 : v 79 := u5x3 h.g20.c2673 b52 b77 b54 b80
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  exact u5x5 h.g41.c5479 b11 b38 b153 b189 b62

theorem d14969 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 153 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 49 ∨ v 189 ∨ v 80 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b54 : v 54 := u5x2 h.g20.c2679 b52 b77 b55 b80
  have b78 : v 78 := u5x2 h.g20.c2661 b52 b77 b55 b80
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b79 : v 79 := u5x3 h.g13.c1454 b20 b77 b22 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g38.c4910 b7 b36 b153 b189 b60

theorem d14970 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b41 : ¬ v 41 := u6x0 (d14964 v h) (neg2 b204) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b8 : v 8 := u6x0 (d14968 v h) b41 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b153 : ¬ v 153 := u4x1 (d8590 v h) b1 b276 b275
  have b55 : v 55 := u10x0 (d14969 v h) b153 b7 (neg2 b8) (neg2 b49) b189 b80 (neg2 b3) b25 (neg2 b225)
  have b23 : ¬ v 23 := u4x1 h.g5.c454 (neg2 b17) (neg2 b49) (neg2 b55)
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b78 : v 78 := u5x2 h.g13.c1442 b20 b77 b23 b80
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b79 : v 79 := u5x3 h.g20.c2673 b52 b77 b54 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g38.c4910 b7 b36 b153 b189 b60

theorem d14971 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : ¬ v 204 := u5x0 (d14970 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b34 : v 34 := u6x1 (d14952 v h) b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : v 12 := u7x0 (d14939 v h) b8 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : v 7 := u7x1 (d14941 v h) b8 b204 b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b144 : ¬ v 144 := u4x0 (d14904 v h) (neg2 b261) (neg2 b5) (neg2 b6)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b79 : v 79 := u7x0 (d14936 v h) b46 b22 (neg2 b41) b80 b77 (neg2 b17)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b240 : v 240 := u9x0 (d14933 v h) b132 b8 (neg2 b41) b204 b80 (neg2 b3) b77 (neg2 b6)
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b27 : ¬ v 27 := u12x0 (d14937 v h) (neg2 b79) b46 (neg2 b12) (neg2 b7) (neg2 b270) (neg2 b168) b204 b344 b341 (neg2 b5) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b194 : v 194 := u5x3 h.g39.c4999 b8 b36 (neg2 b168) (neg2 b240)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6986 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d14973 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 168 ∨ v 80 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b46 : v 46 := u5x2 h.g18.c2354 b44 b77 b47 b80
  have b78 : v 78 := u5x2 h.g18.c2336 b44 b77 b47 b80
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b79 : v 79 := u5x3 h.g13.c1454 b20 b77 b22 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g38.c4919 b7 b36 (neg2 b168) b189 b60

theorem d14974 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u5x0 (d14871 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d14926 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : ¬ v 204 := u5x0 (d14970 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b168 : v 168 := u4x0 (d8021 v h) b204 b25 (neg2 b225)
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b8 : v 8 := u5x0 (d14971 v h) b25 (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b47 : v 47 := u9x0 (d14973 v h) b7 (neg2 b8) (neg2 b41) (neg2 b168) b80 (neg2 b3) b25 (neg2 b225)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b78 : v 78 := u5x2 h.g13.c1442 b20 b77 b23 b80
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b79 : v 79 := u5x3 h.g18.c2348 b44 b77 b46 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g38.c4919 b7 b36 (neg2 b168) b189 b60

theorem d14975 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 72 ∨ v 45 ∨ v 31 ∨ v 47 ∨ ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b46 : v 46 := u5x2 h.g18.c2246 b42 b45 b47 b72
  have b30 : v 30 := u5x2 h.g14.c1650 b26 (neg2 b77) b31 b72
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d14976 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 12 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b69 : ¬ v 69 := u5x1 h.g11.c1243 b8 b12 b14 b80
  have b10 : v 10 := u5x1 h.g12.c1270 b8 b12 b14 b80
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b18 : ¬ v 18 := u9x0 (d14975 v h) b72 b45 b31 b47 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b32 : v 32 := u5x4 h.g15.c1715 b27 (neg2 b77) b74 b31
  have b48 : v 48 := u5x4 h.g18.c2311 b43 b45 b74 b47
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d14977 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 44 ∨ ¬ v 79 ∨ v 73 ∨ v 22 ∨ ¬ v 7 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b76 : v 76 := u5x4 h.g14.c1701 b27 b73 b30 (neg2 b79)
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d14978 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 23 ∨ v 12 ∨ v 20 ∨ ¬ v 7 ∨ v 105 ∨ v 80 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b73 : ¬ v 73 := u5x1 h.g13.c1487 b20 b22 b23 b80
  have b21 : v 21 := u5x1 h.g13.c1514 b20 b22 b23 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b79 : v 79 := u5x3 h.g12.c1264 b8 b10 b12 b80
  have b14 : v 14 := u5x3 h.g12.c1270 b8 b10 b12 b80
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b44 : v 44 := u5x0 h.g18.c2390 b45 b78 b47 b80
  have b46 : ¬ v 46 := u9x0 (d14977 v h) (neg2 b44) (neg2 b79) b73 b22 (neg2 b7) b27 (neg2 b41) (neg2 b25)
  have b76 : v 76 := u5x4 h.g18.c2327 b43 b45 b46 b47
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d14979 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 30 ∨ v 23 ∨ v 12 ∨ v 20 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b76 : v 76 := u5x4 h.g15.c1728 b27 (neg2 b77) b30 (neg2 b79)
  have b32 : v 32 := u5x4 h.g15.c1730 b27 (neg2 b77) b30 (neg2 b79)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  have b21 : v 21 := u5x1 h.g13.c1507 b20 (neg2 b74) b23 b24
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  exact u5x5 h.g12.c1270 b8 b10 b12 b14 b80

theorem d14981 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 30 ∨ v 46 ∨ v 22 ∨ v 11 ∨ v 20 ∨ ¬ v 77 ∨ v 80 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1733 b27 (neg2 b77) b30 b31
  have b76 : v 76 := u5x4 h.g15.c1731 b27 (neg2 b77) b30 b31
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b73 : v 73 := u5x1 h.g18.c2275 b43 b46 b47 b48
  have b79 : ¬ v 79 := u6x0 (d7684 v h) b211 b247 b175 b30 b11
  exact u5x5 h.g13.c1481 b20 (neg2 b73) b22 b79 b80

theorem d14982 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 45 ∨ v 245 ∨ v 209 ∨ v 173 ∨ v 137 ∨ v 30 ∨ v 46 ∨ v 22 ∨ ¬ v 77 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b76 : v 76 := u5x4 h.g15.c1728 b27 (neg2 b77) b30 (neg2 b79)
  have b32 : v 32 := u5x4 h.g15.c1730 b27 (neg2 b77) b30 (neg2 b79)
  have b75 : ¬ v 75 := u8x5 (d11785 v h) b22 b173 b209 b137 b138 b245 (neg2 b76)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  exact u5x5 h.g18.c2323 b43 b45 b46 b75 b48

theorem d14983 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 20 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b23 : ¬ v 23 := u13x0 (d14981 v h) b30 b46 b22 b11 b20 (neg2 b77) b80 b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1514 b20 b22 b23 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b79 : ¬ v 79 := u14x0 (d14982 v h) b45 b245 b209 b173 b137 b30 b46 b22 (neg2 b77) b43 b27 (neg2 b41) (neg2 b25)
  have b78 : v 78 := u5x2 h.g11.c1246 b8 b10 b79 b80
  have b70 : ¬ v 70 := u5x2 h.g12.c1255 b8 b10 b79 b80
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d12733 v h) (neg2 b107) (neg2 b101)

theorem d14984 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b12 : ¬ v 12 := u11x0 (d14983 v h) b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u11x0 (d14976 v h) b12 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b22 : v 22 := u14x0 (d14978 v h) b23 b12 b20 (neg2 b7) b105 b80 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b79 : ¬ v 79 := u13x0 (d14979 v h) b30 b23 b12 b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : ¬ v 69 := u5x1 h.g11.c1237 b8 b12 b79 b80
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u5x2 h.g13.c1505 b20 b21 b23 b80
  have b78 : v 78 := u5x2 h.g13.c1496 b20 b21 b23 b80
  have b44 : v 44 := u5x0 h.g19.c2402 b45 b46 b79 b80
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b76 : v 76 := u7x2 (d12203 v h) (neg2 b41) (neg2 b3) b74 (neg2 b6) b73 (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u10x10 (d12972 v h) (neg2 b78) b28 b167 b239 b204 b166 b238 b236 b164 b132

theorem d14985 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 79 ∨ v 22 ∨ ¬ v 77 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b245 : ¬ v 245 := u3x0 h.g32.c4050 (neg2 b77) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b76 : v 76 := u5x4 h.g15.c1728 b27 (neg2 b77) b30 (neg2 b79)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u9x9 (d11501 v h) (neg2 b77) b248 b138 b210 b174 b175 b211 b139 b30

theorem d14986 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 31 ∨ ¬ v 14 ∨ v 168 ∨ v 204 ∨ v 27 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u5x4 h.g37.c4774 b27 b132 b168 b204
  have b63 : v 63 := u5x4 h.g43.c5993 b31 b132 b168 b204
  exact u4x4 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59) (neg2 b63)

theorem d14989 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 46 ∨ v 110 ∨ v 86 ∨ ¬ v 74 ∨ v 12 ∨ v 44 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b14 : v 14 := u5x3 h.g11.c1243 b8 (neg2 b69) b12 b80
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b88 : ¬ v 88 := u5x4 h.g18.c2274 b43 b73 b46 b47
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d14990 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 22 ∨ v 12 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b30 : v 30 := u5x0 (d14985 v h) (neg2 b79) b22 (neg2 b77) b27
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b18 : v 18 := u14x0 (d14989 v h) b46 b110 b86 (neg2 b74) b12 b44 (neg2 b77) b80 b8 b43 (neg2 b3) (neg2 b41) (neg2 b25)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b60 : v 60 := u5x4 h.g38.c4955 b8 b122 b44 b194
  have b11 : v 11 := u6x4 (d13966 v h) b46 b273 b12 b194 b2
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  exact u4x4 h.g2.c188 (neg2 b7) (neg2 b11) (neg2 b60) (neg2 b62)

theorem d14991 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 12 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b23 : ¬ v 23 := u11x0 (d14976 v h) b12 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b79 : ¬ v 79 := u14x0 (d14990 v h) b22 b12 (neg2 b20) (neg2 b7) (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u5x1 h.g11.c1237 b8 b12 b79 b80
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b78 : v 78 := u5x2 h.g18.c2384 b44 b45 b79 b80
  have b74 : ¬ v 74 := u6x3 (d11500 v h) (neg2 b78) (neg2 b17) b27 b105 (neg2 b25)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b76 : ¬ v 76 := u5x4 h.g12.c1380 b18 b69 b22 b23
  have b31 : v 31 := u5x3 h.g15.c1749 b27 b29 (neg2 b78) b76
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d14992 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 30 ∨ v 46 ∨ v 11 ∨ v 12 ∨ v 44 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b72 : ¬ v 72 := u6x4 (d13553 v h) b12 b174 b246 b210 b11
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b26 : v 26 := u5x0 h.g14.c1647 (neg2 b77) b30 (neg2 b79) b72
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  exact u14x14 (d14989 v h) b18 b46 b110 b86 (neg2 b74) b12 b44 (neg2 b77) b80 b8 b43 (neg2 b3) (neg2 b41) (neg2 b25)

theorem d14993 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 46 ∨ ¬ v 17 ∨ v 11 ∨ v 12 ∨ v 44 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b79 : ¬ v 79 := u15x0 (d14992 v h) b30 b46 b11 b12 b44 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  have b45 : v 45 := u5x1 h.g19.c2402 b44 b46 b79 b80
  exact u4x4 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d14994 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b22 : v 22 := u13x0 (d14991 v h) b12 (neg2 b20) (neg2 b7) (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  exact u14x14 (d14993 v h) b30 b46 (neg2 b17) b11 b12 b44 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25)

theorem d14995 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 77 ∨ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u12x0 (d14984 v h) (neg2 b7) (neg2 b77) b80 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b12 : v 12 := u12x0 (d14994 v h) (neg2 b20) (neg2 b7) (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b79 : ¬ v 79 := u5x1 (d14985 v h) b30 b22 (neg2 b77) b27
  have b45 : v 45 := u5x1 h.g19.c2402 b44 b46 b79 b80
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b78 : v 78 := u5x2 h.g11.c1246 b8 b10 b79 b80
  have b70 : ¬ v 70 := u5x2 h.g12.c1255 b8 b10 b79 b80
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d12733 v h) (neg2 b107) (neg2 b101)

theorem d14996 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 132 ∨ v 204 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  exact u5x5 h.g43.c6011 b31 b132 b47 b204 b63

theorem d14997 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 132 ∨ v 204 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  exact u5x5 h.g41.c5361 b29 b132 b45 b204 b61

theorem d14998 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b7 : ¬ v 7 := u10x0 (d14995 v h) (neg2 b77) b80 b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b14 : ¬ v 14 := u7x0 (d14996 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b10 : ¬ v 10 := u7x0 (d14997 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b78 : v 78 := u5x2 h.g12.c1252 b8 b10 b14 b80
  have b70 : ¬ v 70 := u5x2 h.g12.c1261 b8 b10 b14 b80
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d12733 v h) (neg2 b107) (neg2 b101)

theorem d14999 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 132 ∨ v 23 ∨ v 47 ∨ ¬ v 79 ∨ v 77 ∨ v 80 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b78 : v 78 := u7x0 (d14934 v h) b23 b47 (neg2 b41) b80 b77 (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b74 : ¬ v 74 := u5x2 h.g13.c1451 b20 b77 b23 b80
  have b128 : ¬ v 128 := u3x0 h.g24.c3295 (neg2 b73) b20
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b76 : ¬ v 76 := u3x1 h.g24.c3319 (neg2 b131) b20
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15000 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 74 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  exact u3x3 h.g22.c3096 (neg2 b101) (neg2 b73) b18

theorem d15001 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 78 ∨ ¬ v 7 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  exact u3x3 (d12742 v h) b26 b101 (neg2 b78)

theorem d15002 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 7 ∨ v 77 ∨ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b71 : ¬ v 71 := u5x3 h.g11.c1213 b8 b77 b12 b80
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b132 : v 132 := u7x1 (d14996 v h) (neg2 b14) b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b78 : v 78 := u7x0 (d14934 v h) b23 b47 (neg2 b41) b80 b77 (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b20 : v 20 := u12x0 (d14999 v h) (neg2 b132) b23 b47 (neg2 b79) b77 b80 b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2354 b44 b77 b47 b80
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b18 : ¬ v 18 := u6x0 (d15001 v h) (neg2 b20) (neg2 b78) (neg2 b7) (neg2 b25) (neg2 b17)
  have b76 : ¬ v 76 := u5x4 h.g12.c1401 b18 (neg2 b73) b22 b71
  have b74 : ¬ v 74 := u3x1 (d15000 v h) b18 (neg2 b73)
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15003 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 107 ∨ v 46 ∨ ¬ v 7 ∨ v 77 ∨ v 80 ∨ v 8 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b70 : ¬ v 70 := u5x2 h.g11.c1207 b8 b77 b14 b80
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b45 : v 45 := u5x1 h.g18.c2246 b42 b46 b47 b72
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  exact u5x5 h.g14.c1668 b26 b29 (neg2 b78) b31 b72

theorem d15004 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 77 ∨ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b12 : v 12 := u11x0 (d15002 v h) (neg2 b7) b77 b80 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b79 : v 79 := u7x0 (d14936 v h) b46 b22 (neg2 b41) b80 b77 (neg2 b17)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b23 : ¬ v 23 := u12x0 (d15003 v h) b107 b46 (neg2 b7) b77 b80 b8 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1460 b77 b22 b23 b80
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2354 b44 b77 b46 b80
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b70 : ¬ v 70 := u5x2 h.g11.c1207 b8 b77 b14 b80
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b18 : ¬ v 18 := u6x0 (d15001 v h) (neg2 b20) (neg2 b78) (neg2 b7) (neg2 b25) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d15005 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : ¬ v 77 := u9x0 (d14998 v h) b80 b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u10x0 (d15004 v h) b77 b80 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b14 : ¬ v 14 := u7x0 (d14996 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  exact u5x5 h.g42.c5686 b30 b132 b46 b204 b62

theorem d15006 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 27 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b74 : v 74 := u5x2 h.g15.c1711 b27 (neg2 b77) (neg2 b79) (neg2 b80)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g39.c5016 b20 b127 b163 b199 b235

theorem d15007 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b75 : v 75 := u5x3 h.g15.c1726 b27 (neg2 b77) b30 (neg2 b80)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d15008 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 78 ∨ v 14 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b10 : ¬ v 10 := u7x0 (d14997 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b16 : v 16 := u5x4 h.g12.c1254 b8 b10 b78 b14
  have b64 : ¬ v 64 := u4x3 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  exact u5x5 h.g44.c6336 b32 b132 b48 b204 b64

theorem d15009 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 13 ∨ v 44 ∨ ¬ v 74 ∨ v 47 ∨ v 14 ∨ v 111 ∨ v 20 ∨ v 46 ∨ v 8 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b85 : ¬ v 85 := u3x1 h.g22.c3165 (neg2 b109) b44
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b88 : ¬ v 88 := u5x4 h.g18.c2274 b43 b73 b46 b47
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u5x5 h.g17.c2189 b42 b69 b46 (neg2 b87) b72

theorem d15010 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 132 ∨ ¬ v 74 ∨ v 31 ∨ v 47 ∨ v 14 ∨ v 111 ∨ v 20 ∨ v 46 ∨ v 195 ∨ v 231 ∨ v 105 ∨ v 198 ∨ v 234 ∨ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b240 : ¬ v 240 := u6x2 (d9014 v h) (neg2 b132) b20 b44 b43 b292
  have b35 : v 35 := u5x1 h.g38.c4826 b27 b168 b204 b240
  have b39 : v 39 := u5x1 h.g44.c6063 b31 b47 b204 b240
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b106 : ¬ v 106 := u13x0 (d15009 v h) b13 b44 (neg2 b74) b47 b14 b111 b20 b46 b8 b43 (neg2 b41) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g39.c5061 b20 (neg2 b132) b44 b199 b235

theorem d15011 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 14 ∨ v 22 ∨ v 20 ∨ v 12 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u6x0 (d15006 v h) b20 (neg2 b77) (neg2 b80) b27 b19
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b74 : v 74 := u5x2 h.g15.c1714 b27 (neg2 b77) b31 (neg2 b80)
  have b78 : ¬ v 78 := u5x2 h.g15.c1723 b27 (neg2 b77) b31 (neg2 b80)
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b132 : v 132 := u9x0 (d15008 v h) b78 b14 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b44 : v 44 := u22x0 (d15010 v h) (neg2 b132) (neg2 b74) b31 b47 b14 b111 b20 b46 b195 b231 b105 b198 b234 b204 b8 b43 b27 b19 (neg2 b41) (neg2 b5) (neg2 b17)
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b130 : v 130 := u5x3 h.g24.c3324 (neg2 b132) b128 b129 b131
  have b75 : ¬ v 75 := u3x1 h.g24.c3311 (neg2 b130) b20
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b48 : v 48 := u5x4 h.g18.c2275 b43 b73 b46 b47
  have b76 : v 76 := u5x4 h.g18.c2273 b43 b73 b46 b47
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b21 : v 21 := u5x1 h.g13.c1509 b20 b22 b79 (neg2 b76)
  have b10 : v 10 := u5x1 h.g12.c1266 b8 b12 b79 b16
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15012 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 27 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b75 : v 75 := u5x3 h.g15.c1717 b27 (neg2 b77) (neg2 b78) (neg2 b80)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15013 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 14 ∨ v 20 ∨ v 12 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b22 : v 22 := u15x2 (d15011 v h) (neg2 b23) b14 b20 b12 (neg2 b77) (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1732 b27 (neg2 b77) b31 (neg2 b80)
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d15014 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 31 ∨ ¬ v 74 ∨ v 47 ∨ v 128 ∨ v 44 ∨ ¬ v 132 ∨ v 14 ∨ v 111 ∨ v 20 ∨ ¬ v 7 ∨ v 110 ∨ v 46 ∨ ¬ v 80 ∨ v 8 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b13 : v 13 := u13x1 (d15009 v h) (neg2 b106) b44 (neg2 b74) b47 b14 b111 b20 b46 b8 b43 (neg2 b41) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b28 : ¬ v 28 := u4x2 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b31)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b85 : ¬ v 85 := u3x1 h.g22.c3165 (neg2 b109) b44
  have b130 : v 130 := u5x3 h.g24.c3324 (neg2 b132) b128 b129 b131
  have b88 : ¬ v 88 := u5x4 h.g18.c2274 b43 b73 b46 b47
  have b87 : ¬ v 87 := u3x1 h.g24.c3313 (neg2 b130) b44
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15015 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 47 ∨ v 128 ∨ v 44 ∨ ¬ v 132 ∨ v 14 ∨ v 111 ∨ v 20 ∨ ¬ v 7 ∨ v 110 ∨ v 46 ∨ v 159 ∨ v 195 ∨ v 231 ∨ v 105 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b240 : ¬ v 240 := u6x2 (d9014 v h) (neg2 b132) b20 b44 b43 b292
  have b127 : ¬ v 127 := u5x1 h.g37.c4817 b27 b43 b204 b240
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b31 : v 31 := u22x3 (d15010 v h) b44 (neg2 b132) (neg2 b74) b47 b14 b111 b20 b46 b195 b231 b105 b198 b234 b204 b8 b43 b27 b19 (neg2 b41) (neg2 b5) (neg2 b17)
  have b106 : ¬ v 106 := u18x0 (d15014 v h) (neg2 b31) (neg2 b74) b47 b128 b44 (neg2 b132) b14 b111 b20 (neg2 b7) b110 b46 (neg2 b80) b8 b43 (neg2 b41) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15016 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 128 ∨ v 44 ∨ v 23 ∨ ¬ v 132 ∨ v 14 ∨ v 20 ∨ ¬ v 7 ∨ v 46 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b240 : ¬ v 240 := u6x2 (d9014 v h) (neg2 b132) b20 b44 b43 b292
  have b35 : v 35 := u5x1 h.g38.c4826 b27 b168 b204 b240
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b127 : ¬ v 127 := u5x1 h.g37.c4817 b27 b43 b204 b240
  have b79 : ¬ v 79 := u6x0 (d15006 v h) b20 (neg2 b77) (neg2 b80) b27 b19
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b74 : ¬ v 74 := u24x0 (d15015 v h) b47 b128 b44 (neg2 b132) b14 b111 b20 (neg2 b7) b110 b46 b159 b195 b231 b105 (neg2 b80) b204 b8 b43 b27 b19 (neg2 b41) (neg2 b5) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b75 : v 75 := u5x3 h.g15.c1708 b27 (neg2 b77) b74 (neg2 b80)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b55 : v 55 := u5x3 h.g43.c5934 b23 b127 b47 b235
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b28 : ¬ v 28 := u4x0 h.g7.c581 (neg2 b31) (neg2 b52) (neg2 b55)
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  exact u3x3 h.g24.c3320 (neg2 b131) (neg2 b80) b28

theorem d15017 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 23 ∨ v 14 ∨ v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b132 : v 132 := u9x0 (d15008 v h) b78 b14 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6690 (neg2 b132) b44
  have b240 : ¬ v 240 := u6x2 (d9014 v h) (neg2 b132) b20 b44 b43 b292
  have b35 : v 35 := u5x1 h.g38.c4826 b27 b168 b204 b240
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b47 : v 47 := u19x0 (d15016 v h) b128 b44 b23 (neg2 b132) b14 b20 (neg2 b7) b46 (neg2 b77) (neg2 b80) b204 b8 b43 b27 b19 (neg2 b41) (neg2 b5) (neg2 b17)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b74 : v 74 := u5x2 h.g15.c1714 b27 (neg2 b77) b31 (neg2 b80)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b144 : ¬ v 144 := u5x1 h.g43.c6018 b31 b168 b204 b240
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15018 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 47 ∨ v 23 ∨ v 79 ∨ v 20 ∨ v 12 ∨ v 110 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b48 : v 48 := u5x4 h.g18.c2275 b43 b73 b46 b47
  have b76 : v 76 := u5x4 h.g18.c2273 b43 b73 b46 b47
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b21 : v 21 := u5x1 h.g13.c1515 b20 b22 b23 (neg2 b76)
  have b10 : v 10 := u5x1 h.g12.c1266 b8 b12 b79 b16
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15019 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ v 20 ∨ v 105 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b129 : v 129 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u3x1 h.g24.c3303 (neg2 b129) b20
  have b70 : ¬ v 70 := u3x1 h.g24.c3302 (neg2 b129) b8
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d12733 v h) (neg2 b107) (neg2 b101)

theorem d15020 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 20 ∨ v 12 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b129 : ¬ v 129 := u4x0 (d15019 v h) b20 b105 b8
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b79 : ¬ v 79 := u6x0 (d15006 v h) b20 (neg2 b77) (neg2 b80) b27 b19
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b132 : v 132 := u9x0 (d15008 v h) b78 b14 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b23 : ¬ v 23 := u14x0 (d15013 v h) b14 b20 b12 (neg2 b77) (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : v 44 := u15x0 (d15017 v h) b23 b14 b20 (neg2 b7) (neg2 b77) (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b130 : v 130 := u5x3 h.g24.c3324 (neg2 b132) b128 b129 b131
  have b75 : ¬ v 75 := u3x1 h.g24.c3311 (neg2 b130) b20
  have b74 : v 74 := u5x2 h.g15.c1708 b27 (neg2 b77) b75 (neg2 b80)
  have b47 : v 47 := u16x1 (d15018 v h) b75 b23 b79 b20 b12 b110 (neg2 b77) (neg2 b80) b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b13 : ¬ v 13 := u4x1 h.g1.c133 (neg2 b7) (neg2 b44) (neg2 b47)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15021 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 77 ∨ ¬ v 80 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b74 : v 74 := u5x2 h.g15.c1714 b27 (neg2 b77) b31 (neg2 b80)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15022 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 22 ∨ v 196 ∨ v 124 ∨ v 160 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g42.c5585 b22 b127 b163 b199 b235

theorem d15023 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 111 ∨ v 179 ∨ v 215 ∨ v 251 ∨ v 13 ∨ v 14 ∨ v 110 ∨ v 105 ∨ v 8 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15024 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 20 ∨ ¬ v 7 ∨ v 14 ∨ v 46 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b13 : ¬ v 13 := u4x1 h.g0.c49 (neg2 b7) (neg2 b20) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b74 : v 74 := u5x2 h.g15.c1714 b27 (neg2 b77) b31 (neg2 b80)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b30 : v 30 := u5x2 h.g15.c1732 b27 (neg2 b77) b31 (neg2 b80)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b79 : ¬ v 79 := u8x0 (d15022 v h) b22 b196 b124 b160 (neg2 b77) (neg2 b80) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u11x0 (d15023 v h) b111 b179 b215 b251 b13 b14 b110 b105 b8 b43
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15025 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 27 ∨ v 19 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u5x2 h.g15.c1711 b27 (neg2 b77) (neg2 b79) (neg2 b80)
  have b30 : v 30 := u5x2 h.g15.c1729 b27 (neg2 b77) (neg2 b79) (neg2 b80)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u8x8 (d15022 v h) (neg2 b79) b22 b196 b124 b160 (neg2 b77) (neg2 b80) b27

theorem d15026 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 214 ∨ v 250 ∨ v 142 ∨ v 180 ∨ ¬ v 77 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15027 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 47 ∨ ¬ v 74 ∨ v 131 ∨ v 128 ∨ v 44 ∨ v 111 ∨ ¬ v 132 ∨ v 110 ∨ v 46 ∨ v 105 ∨ v 8 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b85 : ¬ v 85 := u3x1 h.g22.c3165 (neg2 b109) b44
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b130 : v 130 := u5x3 h.g24.c3324 (neg2 b132) b128 b129 b131
  have b88 : ¬ v 88 := u5x4 h.g17.c2193 b42 b69 b46 b47
  have b87 : ¬ v 87 := u3x1 h.g24.c3313 (neg2 b130) b44
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15028 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 23 ∨ v 131 ∨ v 128 ∨ v 44 ∨ v 111 ∨ v 180 ∨ ¬ v 132 ∨ v 110 ∨ v 46 ∨ v 123 ∨ v 195 ∨ v 231 ∨ v 105 ∨ ¬ v 77 ∨ v 198 ∨ v 234 ∨ v 126 ∨ ¬ v 80 ∨ v 8 ∨ v 43 ∨ v 19 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b31 : v 31 := u7x0 (d15026 v h) b214 b250 b142 b180 (neg2 b77) (neg2 b80)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b107 : v 107 := u15x0 (d15027 v h) b47 (neg2 b74) b131 b128 b44 b111 (neg2 b132) b110 b46 b105 b8 b43 (neg2 b41) (neg2 b17)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d15029 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u8x0 (d15005 v h) b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u7x0 (d15025 v h) (neg2 b77) (neg2 b80) b27 b19 (neg2 b25) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b132 : v 132 := u9x0 (d15008 v h) b78 b14 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b23 : ¬ v 23 := u13x0 (d15024 v h) (neg2 b20) (neg2 b7) b14 b46 (neg2 b77) (neg2 b80) b8 b43 b27 b19 (neg2 b25) (neg2 b17)
  have b74 : ¬ v 74 := u25x0 (d15028 v h) b23 b131 b128 b44 b111 b180 (neg2 b132) b110 b46 b123 b195 b231 b105 (neg2 b77) b198 b234 b126 (neg2 b80) b8 b43 b19 (neg2 b41) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b75 : v 75 := u5x3 h.g15.c1708 b27 (neg2 b77) b74 (neg2 b80)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b130 : v 130 := u5x3 h.g24.c3324 (neg2 b132) b128 b129 b131
  have b83 : v 83 := u2x1 h.g24.c3308 (neg2 b130)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b127 : ¬ v 127 := u5x1 h.g37.c4817 b27 b43 b204 b240
  exact u5x5 h.g43.c5931 b23 b127 b47 (neg2 b216) b235

theorem d15030 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 77 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b75 : v 75 := u5x3 h.g15.c1726 b27 (neg2 b77) b30 (neg2 b80)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d15031 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u8x0 (d15005 v h) b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b132 : v 132 := u9x0 (d15008 v h) b78 b14 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b20 : v 20 := u14x1 (d15020 v h) b14 b12 (neg2 b7) (neg2 b77) (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  exact u10x10 (d15029 v h) (neg2 b20) (neg2 b7) (neg2 b77) b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)

theorem d15032 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 253 ∨ v 217 ∨ v 181 ∨ v 148 ∨ v 32 ∨ v 24 ∨ v 20 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u5x3 h.g13.c1447 b20 b77 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d15033 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 74 ∨ v 48 ∨ v 24 ∨ v 20 ∨ v 77 ∨ ¬ v 80 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b47 : v 47 := u5x3 h.g18.c2311 b43 b45 b74 b48
  have b75 : v 75 := u5x3 h.g18.c2305 b43 b45 b74 b48
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b78 : v 78 := u5x2 h.g13.c1441 b20 b77 (neg2 b75) b24
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15034 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 74 ∨ v 48 ∨ ¬ v 80 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b45 : v 45 := u5x1 h.g18.c2311 b43 b74 b47 b48
  have b29 : v 29 := u5x1 h.g15.c1741 b27 b74 b31 (neg2 b80)
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15035 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 44 ∨ ¬ v 78 ∨ v 74 ∨ v 48 ∨ ¬ v 7 ∨ ¬ v 80 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u5x1 h.g15.c1741 b27 b74 b31 (neg2 b80)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b47 : v 47 := u5x3 h.g18.c2311 b43 b45 b74 b48
  exact u4x4 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44) (neg2 b47)

theorem d15036 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 7 ∨ v 20 ∨ v 77 ∨ ¬ v 80 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b74 : ¬ v 74 := u9x0 (d15032 v h) b253 b217 b181 b148 b32 b24 b20 b77
  have b79 : ¬ v 79 := u12x0 (d15033 v h) b74 b48 b24 b20 b77 (neg2 b80) b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1456 b20 b77 b79 b24
  have b78 : v 78 := u5x2 h.g13.c1438 b20 b77 b79 b24
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : v 44 := u5x0 h.g18.c2350 b77 b46 b79 b48
  have b31 : v 31 := u11x0 (d15035 v h) (neg2 b44) (neg2 b78) b74 b48 (neg2 b7) (neg2 b80) b43 b27 (neg2 b41) (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2311 b43 b74 b47 b48
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b75 : v 75 := u5x3 h.g15.c1744 b27 b29 (neg2 b78) (neg2 b80)
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  exact u9x9 (d12976 v h) b29 b241 b205 b169 (neg2 b80) b170 b242 b206 b136

theorem d15037 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 14 ∨ v 20 ∨ v 77 ∨ ¬ v 80 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b16 : ¬ v 16 := u11x0 (d15036 v h) (neg2 b7) b20 b77 (neg2 b80) (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u5x2 h.g11.c1209 b8 b77 b14 b16
  have b78 : v 78 := u5x2 h.g11.c1200 b8 b77 b14 b16
  have b12 : v 12 := u5x2 h.g11.c1218 b8 b77 b14 b16
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b79 : ¬ v 79 := u4x1 (d7686 v h) b30 (neg2 b80) b11
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b24 : v 24 := u5x4 h.g13.c1456 b20 b77 b22 b79
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b44 : v 44 := u5x0 h.g18.c2350 b77 b46 b79 b48
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b31 : v 31 := u11x0 (d15035 v h) (neg2 b44) (neg2 b78) b74 b48 (neg2 b7) (neg2 b80) b43 b27 (neg2 b41) (neg2 b25)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b71 : ¬ v 71 := u9x0 (d11790 v h) b148 b182 b254 b218 b217 b181 b16 b253
  have b45 : v 45 := u5x1 h.g18.c2311 b43 b74 b47 b48
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15038 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 106 ∨ ¬ v 78 ∨ v 20 ∨ v 109 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d15041 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 132 ∨ v 204 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b64 : ¬ v 64 := u4x3 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59)
  exact u5x5 h.g44.c6336 b32 b132 b48 b204 b64

theorem d15042 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 20 ∨ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b7 : ¬ v 7 := u12x0 (d15037 v h) b14 b20 b77 (neg2 b80) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b16 : ¬ v 16 := u7x0 (d15041 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b12 : v 12 := u5x2 h.g11.c1218 b8 b77 b14 b16
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  exact u5x5 h.g42.c5686 b30 b132 b46 b204 b62

theorem d15043 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b14 : v 14 := u12x0 (d15042 v h) b20 b77 (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b74 : ¬ v 74 := u6x0 (d11585 v h) b13 b215 b179 b251 b23
  have b29 : v 29 := u5x1 h.g15.c1741 b27 b74 b31 (neg2 b80)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b76 : v 76 := u5x4 h.g18.c2309 b43 b45 b74 b47
  have b78 : v 78 := u5x2 h.g13.c1443 b20 b77 b23 (neg2 b76)
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15045 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 74 ∨ v 14 ∨ v 44 ∨ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b16 : v 16 := u5x4 h.g11.c1200 b8 b77 b78 b14
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b87 : ¬ v 87 := u5x3 h.g18.c2335 b44 b77 b78 b48
  have b79 : v 79 := u5x3 h.g18.c2332 b44 b77 b78 b48
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d15046 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 14 ∨ ¬ v 20 ∨ v 77 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : v 78 := u12x0 (d15045 v h) (neg2 b74) b14 b44 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b105 : v 105 := u6x4 (d11500 v h) (neg2 b78) (neg2 b17) b27 (neg2 b74) (neg2 b25)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b18 : v 18 := u3x0 (d15000 v h) (neg2 b74) (neg2 b73)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b7 : ¬ v 7 := u6x3 (d15001 v h) (neg2 b18) (neg2 b20) (neg2 b78) (neg2 b25) (neg2 b17)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b58 : v 58 := u5x4 h.g36.c4548 b26 b132 b42 b204
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d15047 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 78 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b73 : v 73 := u5x1 h.g14.c1696 b27 (neg2 b78) b31 (neg2 b80)
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b177 : ¬ v 177 := u3x0 h.g27.c3610 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15048 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 14 ∨ v 77 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b16 : ¬ v 16 := u7x0 (d15041 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b12 : v 12 := u5x2 h.g11.c1218 b8 b77 b14 b16
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  exact u5x5 h.g42.c5686 b30 b132 b46 b204 b62

theorem d15049 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 23 ∨ v 47 ∨ v 18 ∨ v 74 ∨ v 14 ∨ v 44 ∨ v 77 ∨ v 8 ∨ v 43 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : ¬ v 72 := u5x4 h.g11.c1217 b8 b77 b12 b14
  have b16 : v 16 := u5x4 h.g11.c1218 b8 b77 b12 b14
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b73 : v 73 := u5x1 h.g18.c2257 b43 b74 b47 b48
  have b46 : v 46 := u5x2 h.g18.c2356 b44 b77 b47 b48
  have b22 : v 22 := u5x2 h.g12.c1406 b18 (neg2 b73) b23 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15050 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 7 ∨ v 74 ∨ v 14 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 80 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b18 : ¬ v 18 := u6x0 (d15001 v h) (neg2 b20) (neg2 b78) (neg2 b7) (neg2 b25) (neg2 b17)
  have b31 : v 31 := u6x0 (d15047 v h) (neg2 b78) (neg2 b7) (neg2 b20) (neg2 b80) b27
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b12 : v 12 := u13x0 (d15049 v h) b23 b47 b18 b74 b14 b44 b77 b8 b43 (neg2 b3) (neg2 b41) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b48 : v 48 := u5x4 h.g18.c2356 b44 b77 b46 b47
  have b79 : ¬ v 79 := u4x1 (d7686 v h) b30 (neg2 b80) b11
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b70 : ¬ v 70 := u5x2 h.g11.c1203 b8 b77 b79 b16
  have b73 : ¬ v 73 := u5x1 h.g12.c1408 b18 b22 b23 b24
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d15051 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 180 ∨ v 74 ∨ v 14 ∨ v 44 ∨ v 77 ∨ ¬ v 80 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b16 : v 16 := u5x4 h.g11.c1200 b8 b77 b78 b14
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b23 : ¬ v 23 := u9x0 (d15034 v h) b74 b48 (neg2 b80) b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b47 : v 47 := u5x3 h.g18.c2338 b44 b77 b78 b48
  have b79 : v 79 := u5x3 h.g18.c2332 b44 b77 b78 b48
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d15052 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 77 ∨ ¬ v 80 ∨ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : v 20 := u11x0 (d15043 v h) b77 (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : ¬ v 74 := u12x0 (d15046 v h) b14 (neg2 b20) b77 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b132 : v 132 := u9x0 (d15048 v h) b14 b77 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b78 : v 78 := u14x0 (d15051 v h) b180 b74 b14 b44 b77 (neg2 b80) b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u14x14 (d15050 v h) (neg2 b78) (neg2 b7) b74 b14 (neg2 b20) b77 (neg2 b80) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)

theorem d15053 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b80 : v 80 := u8x0 (d15005 v h) b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u8x0 (d15031 v h) b204 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b20 : v 20 := u11x0 (d15043 v h) b77 (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b14 : v 14 := u11x0 (d15052 v h) b77 (neg2 b80) b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b132 : v 132 := u7x1 (d14996 v h) (neg2 b14) b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b74 : ¬ v 74 := u6x0 (d11585 v h) b13 b215 b179 b251 b23
  have b78 : ¬ v 78 := u6x1 (d15047 v h) b31 (neg2 b7) (neg2 b20) (neg2 b80) b27
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b29 : v 29 := u5x1 h.g15.c1741 b27 b74 b31 (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1687 b27 b74 b31 (neg2 b80)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b48 : v 48 := u5x4 h.g18.c2338 b44 b77 b78 b47
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b79 : v 79 := u5x3 h.g12.c1248 b8 b10 b78 b16
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b253 : ¬ v 253 := u3x0 h.g33.c4099 (neg2 b73) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d15054 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 20 ∨ v 80 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b12 : ¬ v 12 := u11x0 (d14983 v h) b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u11x0 (d14976 v h) b12 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b69 : ¬ v 69 := u5x1 h.g11.c1243 b8 b12 b14 b80
  have b10 : v 10 := u5x1 h.g12.c1270 b8 b12 b14 b80
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b22 : v 22 := u5x2 h.g13.c1514 b20 b21 b23 b80
  have b74 : ¬ v 74 := u5x2 h.g13.c1505 b20 b21 b23 b80
  have b78 : v 78 := u5x2 h.g13.c1496 b20 b21 b23 b80
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b133 : ¬ v 133 := u3x0 h.g24.c3329 (neg2 b78) b29
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : ¬ v 79 := u13x0 (d14979 v h) b30 b23 b12 b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  exact u7x7 (d12203 v h) (neg2 b41) (neg2 b3) b76 b74 (neg2 b6) b73 (neg2 b25)

theorem d15055 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 20 ∨ v 80 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b14 : v 14 := u11x0 (d15054 v h) b20 b80 (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b12 : ¬ v 12 := u11x0 (d14983 v h) b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u11x0 (d14976 v h) b12 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b21 : v 21 := u5x1 h.g13.c1505 b20 (neg2 b74) b23 b80
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b79 : v 79 := u5x3 h.g11.c1246 b8 b10 b78 b80
  have b22 : v 22 := u14x0 (d14978 v h) b23 b12 b20 (neg2 b7) b105 b80 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b30 : v 30 := u13x1 (d14979 v h) (neg2 b79) b23 b12 b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d15056 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b12 : ¬ v 12 := u11x0 (d14983 v h) b20 (neg2 b77) b80 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b14 : v 14 := u11x0 (d15054 v h) b20 b80 (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b74 : ¬ v 74 := u11x0 (d15055 v h) b20 b80 (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b32 : v 32 := u5x4 h.g15.c1715 b27 (neg2 b77) b74 b31
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b45 : v 45 := u5x1 h.g18.c2311 b43 b74 b47 b48
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  exact u4x4 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d15057 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 78 ∨ ¬ v 74 ∨ v 44 ∨ v 28 ∨ v 80 ∨ ¬ v 77 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  have b69 : ¬ v 69 := u5x1 h.g11.c1225 b8 b78 b14 b80
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b79 : v 79 := u5x3 h.g18.c2384 b44 b45 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b87 : ¬ v 87 := u5x3 h.g18.c2387 b44 b45 b78 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b30 : v 30 := u5x2 h.g14.c1650 b26 (neg2 b77) b31 b72
  have b88 : ¬ v 88 := u3x1 h.g29.c3786 (neg2 b203) b44
  have b71 : v 71 := u8x3 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b72 b69 (neg2 b17) (neg2 b25)
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b109 : ¬ v 109 := u3x0 h.g22.c3165 (neg2 b85) b44
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d15058 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 80 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u10x0 (d15056 v h) b80 (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b14 : v 14 := u13x0 (d15057 v h) b78 (neg2 b74) b44 b28 b80 (neg2 b77) (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b45 : v 45 := u5x1 h.g18.c2390 b44 b78 b47 b80
  have b12 : v 12 := u12x0 (d14994 v h) (neg2 b20) (neg2 b7) (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b79 : v 79 := u5x3 h.g11.c1246 b8 b10 b78 b80
  exact u5x5 (d14985 v h) b30 (neg2 b79) b22 (neg2 b77) b27

theorem d15059 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u10x0 (d15056 v h) b80 (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b74 : ¬ v 74 := u9x0 (d15058 v h) b80 (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b46 : v 46 := u5x2 h.g19.c2402 b44 b45 b79 b80
  have b12 : v 12 := u12x0 (d14994 v h) (neg2 b20) (neg2 b7) (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  exact u4x4 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41) (neg2 b46)

theorem d15060 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 47 ∨ ¬ v 74 ∨ v 20 ∨ v 79 ∨ v 46 ∨ v 8 ∨ v 43 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b76 : v 76 := u5x4 h.g18.c2273 b43 b73 b46 b47
  have b48 : v 48 := u5x4 h.g18.c2275 b43 b73 b46 b47
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b10 : v 10 := u5x1 h.g12.c1257 b8 (neg2 b70) b79 b16
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15061 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 44 ∨ v 22 ∨ ¬ v 74 ∨ v 20 ∨ v 110 ∨ v 79 ∨ v 46 ∨ v 8 ∨ v 43 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : ¬ v 109 := u11x0 (d15060 v h) b47 (neg2 b74) b20 b79 b46 b8 b43 (neg2 b3) (neg2 b41) (neg2 b17)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b72 : ¬ v 72 := u3x1 h.g22.c3186 (neg2 b112) b8
  have b76 : ¬ v 76 := u3x1 h.g22.c3187 (neg2 b112) b20
  have b88 : ¬ v 88 := u3x1 h.g23.c3189 (neg2 b112) b44
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b85 : ¬ v 85 := u5x1 h.g18.c2300 b43 b46 b47 b76
  have b73 : v 73 := u5x1 h.g18.c2273 b43 b46 b47 b76
  have b18 : v 18 := u5x0 h.g12.c1403 (neg2 b73) b22 (neg2 b75) b72
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d15062 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 31 ∨ ¬ v 74 ∨ ¬ v 80 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  exact u7x7 (d15026 v h) b31 b214 b250 b142 b180 (neg2 b77) (neg2 b80)

theorem d15063 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 74 ∨ v 20 ∨ v 110 ∨ v 79 ∨ ¬ v 80 ∨ ¬ v 77 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1732 b27 (neg2 b77) b31 (neg2 b80)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b23 : v 23 := u5x0 (d15062 v h) b31 (neg2 b74) (neg2 b80) (neg2 b77)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b109 : ¬ v 109 := u11x0 (d15060 v h) b47 (neg2 b74) b20 b79 b46 b8 b43 (neg2 b3) (neg2 b41) (neg2 b17)
  have b44 : v 44 := u13x1 (d15061 v h) b47 b22 (neg2 b74) b20 b110 b79 b46 b8 b43 (neg2 b3) (neg2 b41) (neg2 b17)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  exact u3x3 h.g29.c3775 (neg2 b202) (neg2 b75) b20

theorem d15064 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 20 ∨ ¬ v 80 ∨ ¬ v 77 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b79 : ¬ v 79 := u7x0 (d15025 v h) (neg2 b77) (neg2 b80) b27 b19 (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b31 : v 31 := u15x0 (d15063 v h) (neg2 b74) b20 b110 b79 (neg2 b80) (neg2 b77) (neg2 b204) b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b75 : v 75 := u16x0 (d15018 v h) b47 b23 b79 b20 b12 b110 (neg2 b77) (neg2 b80) b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d15065 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 201 ∨ v 202 ∨ ¬ v 80 ∨ ¬ v 77 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15066 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 82 ∨ v 39 ∨ v 23 ∨ ¬ v 75 ∨ v 198 ∨ v 234 ∨ v 162 ∨ ¬ v 77 ∨ v 27 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3504 (neg2 b82) b35
  exact u11x11 (d12811 v h) (neg2 b77) b23 b39 (neg2 b75) b27 b19 b196 b198 b234 b160 b162

theorem d15067 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 80 ∨ ¬ v 77 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b74 : ¬ v 74 := u13x0 (d15064 v h) b20 (neg2 b80) (neg2 b77) (neg2 b204) b8 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b75 : v 75 := u5x3 h.g15.c1708 b27 (neg2 b77) b74 (neg2 b80)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b28 : v 28 := u6x0 (d15065 v h) b201 b202 (neg2 b80) (neg2 b77) (neg2 b204)
  have b44 : ¬ v 44 := u4x3 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b41)
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b127 : v 127 := u5x1 h.g39.c5037 b20 b44 (neg2 b204) b235
  have b132 : ¬ v 132 := u5x1 h.g39.c5064 b20 b44 (neg2 b204) b235
  have b36 : v 36 := u5x1 h.g39.c5091 b20 b44 (neg2 b204) b235
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b39 : ¬ v 39 := u4x3 h.g6.c525 (neg2 b28) (neg2 b31) (neg2 b36)
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b199 : v 199 := u5x3 h.g43.c5982 b23 b39 b47 b235
  exact u5x5 h.g37.c4793 b27 b132 b43 (neg2 b199) b240

theorem d15068 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 74 ∨ v 44 ∨ v 12 ∨ v 79 ∨ v 14 ∨ v 78 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b88 : ¬ v 88 := u3x1 h.g23.c3189 (neg2 b112) b44
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u5x1 h.g12.c1272 b8 b12 b14 b16
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u3x3 h.g26.c3560 (neg2 b169) (neg2 b74) b21

theorem d15069 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 47 ∨ ¬ v 74 ∨ v 44 ∨ v 28 ∨ v 111 ∨ v 110 ∨ v 46 ∨ ¬ v 80 ∨ v 105 ∨ ¬ v 77 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b85 : ¬ v 85 := u3x1 h.g22.c3165 (neg2 b109) b44
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b202 : v 202 := u6x2 (d15065 v h) b28 b201 (neg2 b80) (neg2 b77) (neg2 b204)
  have b88 : ¬ v 88 := u5x4 h.g17.c2193 b42 b69 b46 b47
  have b87 : ¬ v 87 := u3x1 h.g29.c3778 (neg2 b202) b44
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15070 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u8x0 (d15059 v h) (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u12x0 (d15067 v h) (neg2 b80) (neg2 b77) (neg2 b204) b8 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b79 : ¬ v 79 := u7x0 (d15025 v h) (neg2 b77) (neg2 b80) b27 b19 (neg2 b25) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b7 : v 7 := u14x0 (d15068 v h) (neg2 b74) b44 b12 b79 b14 b78 (neg2 b204) b8 b43 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b23 : ¬ v 23 := u13x0 (d15024 v h) (neg2 b20) (neg2 b7) b14 b46 (neg2 b77) (neg2 b80) b8 b43 b27 b19 (neg2 b25) (neg2 b17)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b107 : v 107 := u16x0 (d15069 v h) b47 (neg2 b74) b44 b28 b111 b110 b46 (neg2 b80) b105 (neg2 b77) (neg2 b204) b8 b43 (neg2 b41) (neg2 b17)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d15071 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b80 : v 80 := u8x0 (d15059 v h) (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b20 : v 20 := u12x0 (d15067 v h) (neg2 b80) (neg2 b77) (neg2 b204) b8 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b74 : ¬ v 74 := u8x0 (d15070 v h) (neg2 b77) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b202 : v 202 := u6x2 (d15065 v h) b28 b201 (neg2 b80) (neg2 b77) (neg2 b204)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b91 : v 91 := u2x1 h.g29.c3772 (neg2 b202)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b266 : ¬ v 266 := u3x0 h.g45.c6477 (neg2 b180) b23
  have b261 : v 261 := u3x2 (d12719 v h) (neg2 b180) b14
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d15072 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 20 ∨ v 80 ∨ v 77 ∨ v 8 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  exact u7x7 (d15038 v h) (neg2 b74) b106 (neg2 b78) b20 b109 (neg2 b25) (neg2 b17)

theorem d15073 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 106 ∨ v 80 ∨ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b70 : ¬ v 70 := u5x2 h.g11.c1207 b8 b77 b14 b80
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b7 : ¬ v 7 := u12x3 (d15003 v h) (neg2 b23) b107 b46 b77 b80 b8 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b13 : v 13 := u4x1 (d7922 v h) b80 b7 b11
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  exact u3x3 h.g22.c3096 (neg2 b101) (neg2 b73) b18

theorem d15074 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ v 77 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b23 : ¬ v 23 := u11x0 (d15073 v h) b106 b80 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b78 : v 78 := u5x2 h.g13.c1442 b20 b77 b23 b80
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b76 : ¬ v 76 := u3x1 h.g29.c3783 (neg2 b203) b20
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b45 : v 45 := u5x1 h.g18.c2327 b43 b46 b47 b76
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15075 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 80 ∨ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b106 : v 106 := u11x1 (d15073 v h) (neg2 b23) b80 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  exact u3x3 h.g22.c3138 (neg2 b106) (neg2 b78) b27

theorem d15076 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 74 ∨ ¬ v 20 ∨ v 80 ∨ v 109 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u6x4 (d11500 v h) (neg2 b78) (neg2 b17) b27 (neg2 b74) (neg2 b25)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b18 : v 18 := u3x0 (d15000 v h) (neg2 b74) (neg2 b73)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b7 : ¬ v 7 := u6x3 (d15001 v h) (neg2 b18) (neg2 b20) (neg2 b78) (neg2 b25) (neg2 b17)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b79 : v 79 := u8x4 (d12652 v h) b80 (neg2 b73) (neg2 b5) (neg2 b18) (neg2 b69) (neg2 b2) (neg2 b6)
  have b70 : ¬ v 70 := u5x1 (d14912 v h) (neg2 b110) (neg2 b74) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b88 : ¬ v 88 := u3x1 h.g29.c3786 (neg2 b203) b44
  have b72 : ¬ v 72 := u3x1 h.g29.c3782 (neg2 b203) b8
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b45 : v 45 := u5x1 h.g17.c2225 b42 b70 (neg2 b87) b72
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15077 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 44 ∨ v 80 ∨ v 77 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d15078 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 106 ∨ v 44 ∨ v 28 ∨ v 80 ∨ v 77 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : v 78 := u7x0 (d15077 v h) b44 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b70 : ¬ v 70 := u5x2 h.g11.c1207 b8 b77 b14 b80
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b79 : v 79 := u7x0 (d14936 v h) b46 b22 (neg2 b41) b80 b77 (neg2 b17)
  have b87 : ¬ v 87 := u5x3 h.g18.c2351 b44 b77 b46 b80
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  exact u3x3 h.g29.c3786 (neg2 b203) (neg2 b88) b44

theorem d15079 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 79 ∨ v 47 ∨ v 74 ∨ ¬ v 78 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d15080 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 77 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b20 : v 20 := u11x0 (d15074 v h) b80 b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b23 : ¬ v 23 := u10x0 (d15075 v h) b80 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b78 : v 78 := u7x0 (d15077 v h) b44 b80 b77 b8 (neg2 b3) (neg2 b41)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b74 : ¬ v 74 := u13x1 (d15076 v h) (neg2 b78) (neg2 b20) b80 b109 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b14 : v 14 := u12x0 (d15078 v h) b106 b44 b28 b80 b77 (neg2 b204) b8 b43 (neg2 b3) (neg2 b41) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b46 : v 46 := u5x2 h.g18.c2354 b44 b77 b47 b80
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b79 : v 79 := u5x3 h.g11.c1210 b8 b77 b12 b80
  have b76 : v 76 := u9x0 (d15079 v h) (neg2 b79) b47 b74 (neg2 b78) b43 b27 (neg2 b41) (neg2 b25)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15081 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 74 ∨ v 20 ∨ v 109 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  exact u7x7 (d15038 v h) (neg2 b74) b106 (neg2 b78) b20 b109 (neg2 b25) (neg2 b17)

theorem d15082 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 74 ∨ v 20 ∨ v 77 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b78 : ¬ v 78 := u7x0 (d15081 v h) (neg2 b74) b20 b109 b27 (neg2 b25) (neg2 b17)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b7 : ¬ v 7 := u12x0 (d15037 v h) b14 b20 b77 (neg2 b80) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b44 : v 44 := u12x3 (d15045 v h) b78 (neg2 b74) b14 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b16 : v 16 := u5x4 h.g11.c1200 b8 b77 b78 b14
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b79 : v 79 := u5x3 h.g13.c1447 b20 b77 (neg2 b74) b24
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  exact u3x3 h.g29.c3776 (neg2 b202) (neg2 b79) b28

theorem d15083 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 20 ∨ v 77 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b14 : v 14 := u12x0 (d15082 v h) (neg2 b74) b20 b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15084 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 2 ∨ v 14 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 80 ∨ v 77 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b48 : v 48 := u9x2 (d15034 v h) (neg2 b23) b74 (neg2 b80) b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b73 : v 73 := u5x1 h.g14.c1687 b27 b74 b31 (neg2 b80)
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b70 : ¬ v 70 := u5x2 h.g11.c1209 b8 b77 b14 b16
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  exact u3x3 h.g22.c3096 (neg2 b101) (neg2 b73) b18

theorem d15085 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 271 ∨ ¬ v 172 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  exact u3x3 (d12734 v h) (neg2 b271) b266 (neg2 b261)

theorem d15086 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 78 ∨ v 20 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15071 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u11x0 (d15083 v h) b20 b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b7 : ¬ v 7 := u12x0 (d15037 v h) b14 b20 b77 (neg2 b80) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b23 : ¬ v 23 := u14x0 (d15084 v h) (neg2 b2) b14 (neg2 b78) b74 (neg2 b80) b77 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b29 : ¬ v 29 := u6x0 (d15085 v h) (neg2 b271) (neg2 b172) (neg2 b3) (neg2 b25) (neg2 b17)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b75 : v 75 := u5x3 h.g15.c1744 b27 b29 (neg2 b78) (neg2 b80)
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  have b31 : v 31 := u5x3 h.g15.c1750 b27 b29 (neg2 b78) (neg2 b80)
  have b170 : v 170 := u4x2 h.g27.c3581 (neg2 b172) b169 b171
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b21 : v 21 := u3x2 h.g27.c3568 (neg2 b170) (neg2 b75)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2311 b43 b45 b74 b47
  have b76 : v 76 := u5x4 h.g18.c2309 b43 b45 b74 b47
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b22 : v 22 := u5x2 h.g13.c1461 b20 b77 b23 (neg2 b76)
  have b12 : v 12 := u5x2 h.g11.c1218 b8 b77 b14 b16
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d15087 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 20 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15071 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b14 : v 14 := u9x0 (d15086 v h) (neg2 b78) b20 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15088 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 78 ∨ v 74 ∨ v 20 ∨ ¬ v 80 ∨ v 77 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b79 : v 79 := u5x3 h.g13.c1438 b20 b77 b78 b24
  exact u12x12 (d15033 v h) (neg2 b79) b74 b48 b24 b20 b77 (neg2 b80) b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)

theorem d15089 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15071 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : ¬ v 74 := u11x0 (d15083 v h) b20 b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b78 : ¬ v 78 := u8x0 (d15087 v h) b20 b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u12x0 (d15088 v h) b78 b74 b20 (neg2 b80) b77 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1209 b8 b77 (neg2 b70) b16
  have b79 : v 79 := u5x3 h.g11.c1203 b8 b77 (neg2 b70) b16
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b76 : ¬ v 76 := u5x4 h.g13.c1443 b20 b77 b78 b23
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  exact u5x5 h.g18.c2309 b43 b45 b74 b47 b76

theorem d15090 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 74 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 109 ∨ ¬ v 204 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u6x4 (d11500 v h) (neg2 b78) (neg2 b17) b27 (neg2 b74) (neg2 b25)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b18 : v 18 := u3x0 (d15000 v h) (neg2 b74) (neg2 b73)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b7 : ¬ v 7 := u6x3 (d15001 v h) (neg2 b18) (neg2 b20) (neg2 b78) (neg2 b25) (neg2 b17)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  have b70 : ¬ v 70 := u5x1 (d14912 v h) (neg2 b110) (neg2 b74) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b87 : ¬ v 87 := u3x1 h.g29.c3778 (neg2 b202) b44
  have b71 : ¬ v 71 := u3x1 h.g29.c3774 (neg2 b202) b8
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  exact u5x5 h.g17.c2223 b42 b45 b70 b71 (neg2 b88)

theorem d15091 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u13x0 (d15090 v h) (neg2 b74) (neg2 b20) (neg2 b80) b109 (neg2 b204) b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b14 : v 14 := u12x2 (d15045 v h) b78 (neg2 b74) b44 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15092 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 270 ∨ ¬ v 172 ∨ v 269 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b271 : ¬ v 271 := u6x1 (d15085 v h) (neg2 b29) (neg2 b172) (neg2 b3) (neg2 b25) (neg2 b17)
  have b265 : v 265 := u4x1 (d10770 v h) (neg2 b172) b21 b10
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  exact u2x2 (d7544 v h) (neg2 b272) b267

theorem d15093 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 201 ∨ ¬ v 78 ∨ v 203 ∨ v 44 ∨ ¬ v 80 ∨ ¬ v 204 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b87 : ¬ v 87 := u3x1 h.g29.c3778 (neg2 b202) b44
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b29 : ¬ v 29 := u7x0 (d15092 v h) b270 (neg2 b172) b269 (neg2 b3) (neg2 b25) (neg2 b17)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  exact u4x4 h.g27.c3581 (neg2 b172) b169 b170 b171

theorem d15094 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15071 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u7x0 (d15089 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u11x0 (d15091 v h) (neg2 b20) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b7 : v 7 := u10x0 (d15093 v h) b201 (neg2 b78) b203 b44 (neg2 b80) (neg2 b204) (neg2 b3) (neg2 b25) (neg2 b225)
  have b14 : v 14 := u14x3 (d15050 v h) (neg2 b78) (neg2 b7) b74 (neg2 b20) b77 (neg2 b80) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b31 : v 31 := u6x0 (d15047 v h) (neg2 b78) (neg2 b7) (neg2 b20) (neg2 b80) b27
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d15095 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 78 ∨ v 74 ∨ v 44 ∨ ¬ v 80 ∨ v 77 ∨ v 8 ∨ v 43 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : v 16 := u5x4 h.g11.c1200 b8 b77 b78 b14
  have b180 : v 180 := u14x1 (d15051 v h) b78 b74 b14 b44 b77 (neg2 b80) b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b23 : ¬ v 23 := u9x0 (d15034 v h) b74 b48 (neg2 b80) b43 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b47 : v 47 := u5x3 h.g18.c2338 b44 b77 b78 b48
  have b79 : v 79 := u5x3 h.g18.c2332 b44 b77 b78 b48
  have b73 : v 73 := u5x1 h.g14.c1685 b27 b74 (neg2 b79) b32
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b177 : ¬ v 177 := u3x0 h.g27.c3610 (neg2 b73) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d15096 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b204 : v 204 := u7x0 (d15053 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15071 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b80 : v 80 := u10x0 (d15080 v h) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b20 : v 20 := u7x0 (d15089 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b74 : ¬ v 74 := u11x0 (d15091 v h) (neg2 b20) b77 (neg2 b204) b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b78 : ¬ v 78 := u7x0 (d15094 v h) b8 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : v 14 := u13x0 (d15095 v h) b78 b74 b44 (neg2 b80) b77 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b48 : v 48 := u5x4 h.g18.c2338 b44 b77 b78 b47
  have b73 : v 73 := u5x1 h.g14.c1687 b27 b74 b31 (neg2 b80)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b253 : ¬ v 253 := u3x0 h.g33.c4099 (neg2 b73) b24
  have b181 : ¬ v 181 := u3x0 h.g27.c3635 (neg2 b73) b24
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b79 : v 79 := u5x3 h.g11.c1203 b8 b77 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d15097 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 86 ∨ v 87 ∨ v 75 ∨ ¬ v 77 ∨ v 44 ∨ v 20 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b239 : v 239 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u3x1 h.g32.c4018 (neg2 b239) b44
  have b76 : ¬ v 76 := u3x1 h.g32.c4015 (neg2 b239) b20
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b30 : v 30 := u5x2 h.g15.c1725 b27 (neg2 b77) b75 b76
  have b46 : v 46 := u5x2 h.g18.c2294 b43 (neg2 b85) b75 b76
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d15098 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 80 ∨ ¬ v 77 ∨ v 7 ∨ v 44 ∨ v 28 ∨ v 20 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b78 : ¬ v 78 := u7x0 (d15081 v h) (neg2 b74) b20 b109 b27 (neg2 b25) (neg2 b17)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u4x2 (d7898 v h) b80 b78 b7
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  have b239 : ¬ v 239 := u11x0 (d15097 v h) b86 b87 b75 (neg2 b77) b44 b20 b43 b27 (neg2 b41) (neg2 b25)
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b88 : ¬ v 88 := u3x1 h.g29.c3786 (neg2 b203) b44
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  exact u4x4 h.g27.c3581 (neg2 b172) b169 b170 b171

theorem d15099 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 86 ∨ ¬ v 78 ∨ v 74 ∨ ¬ v 77 ∨ v 44 ∨ v 20 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b239 : v 239 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b88 : ¬ v 88 := u3x1 h.g32.c4018 (neg2 b239) b44
  have b76 : ¬ v 76 := u3x1 h.g32.c4015 (neg2 b239) b20
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b31 : v 31 := u5x3 h.g15.c1722 b27 (neg2 b77) (neg2 b78) b76
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d15100 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 77 ∨ v 7 ∨ v 44 ∨ v 28 ∨ v 20 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b74 : ¬ v 74 := u12x0 (d15098 v h) b80 (neg2 b77) b7 b44 b28 b20 b43 b27 (neg2 b41) (neg2 b25) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b78 : v 78 := u4x1 (d7898 v h) b80 b79 b7
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  have b239 : ¬ v 239 := u11x0 (d15099 v h) b86 (neg2 b78) b74 (neg2 b77) b44 b20 b43 b27 (neg2 b41) (neg2 b25)
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b88 : ¬ v 88 := u3x1 h.g29.c3786 (neg2 b203) b44
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  exact u4x4 h.g27.c3581 (neg2 b172) b169 b170 b171

theorem d15101 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 235 ∨ v 161 ∨ v 197 ∨ v 125 ∨ v 198 ∨ v 162 ∨ v 126 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 20 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g39.c5016 b20 b127 b163 b199 b235

theorem d15102 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 7 ∨ v 44 ∨ v 28 ∨ v 20 ∨ v 43 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b80 : v 80 := u11x0 (d15100 v h) (neg2 b77) b7 b44 b28 b20 b43 b27 (neg2 b41) (neg2 b25) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b79 : ¬ v 79 := u7x0 (d15025 v h) (neg2 b77) (neg2 b80) b27 b19 (neg2 b25) (neg2 b17)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b76 : ¬ v 76 := u3x1 h.g22.c3187 (neg2 b112) b20
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b74 : ¬ v 74 := u13x0 (d15101 v h) b235 b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  exact u9x9 (d12976 v h) b29 b241 b205 b169 (neg2 b80) b170 b242 b206 b136

theorem d15103 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 80 ∨ v 77 ∨ v 109 ∨ v 44 ∨ v 20 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b78 : ¬ v 78 := u7x0 (d15081 v h) (neg2 b74) b20 b109 b27 (neg2 b25) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d15104 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u6x0 (d15096 v h) (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b77 : ¬ v 77 := u12x0 (d15102 v h) b7 b44 b28 b20 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b74 : ¬ v 74 := u10x0 (d15103 v h) b80 b77 b109 b44 b20 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b240 : v 240 := u5x4 h.g37.c4790 b27 b132 b43 b204
  have b10 : ¬ v 10 := u7x0 (d14997 v h) b132 b204 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b79 : v 79 := u7x2 (d14861 v h) (neg2 b59) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b239 : v 239 := u5x4 h.g32.c4020 (neg2 b240) b236 b237 b238
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b96 : v 96 := u2x1 h.g32.c4012 (neg2 b239)
  have b88 : ¬ v 88 := u3x1 h.g32.c4018 (neg2 b239) b44
  have b76 : ¬ v 76 := u3x1 h.g32.c4015 (neg2 b239) b20
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b167 : ¬ v 167 := u3x0 h.g26.c3555 (neg2 b96) b60
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  exact u2x2 h.g56.c7512 (neg2 b265) (neg2 b267)

theorem d15105 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 29 ∨ ¬ v 204 ∨ v 201 ∨ v 74 ∨ v 200 ∨ v 28 ∨ v 20 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b76 : v 76 := u5x4 h.g15.c1737 b27 b29 b74 (neg2 b79)
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  exact u3x3 h.g29.c3783 (neg2 b203) (neg2 b76) b20

theorem d15106 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ v 77 ∨ v 44 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15107 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u6x0 (d15096 v h) (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u12x0 (d15102 v h) b7 b44 b28 b20 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b79 : v 79 := u7x0 (d15106 v h) b80 b77 b44 b20 (neg2 b41) (neg2 b17)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b74 : ¬ v 74 := u10x0 (d15103 v h) b80 b77 b109 b44 b20 b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b204 : v 204 := u8x0 (d15104 v h) (neg2 b78) b80 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b29 : v 29 := u9x1 (d15105 v h) (neg2 b79) (neg2 b204) b201 b74 b200 b28 b20 b27
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b270 : v 270 := u7x1 (d15092 v h) (neg2 b29) (neg2 b172) b269 (neg2 b3) (neg2 b25) (neg2 b17)
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d15108 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b8 : v 8 := u6x0 (d15096 v h) (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u12x0 (d15102 v h) b7 b44 b28 b20 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b78 : ¬ v 78 := u7x0 (d15107 v h) b80 (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41) (neg2 b47)

theorem d15109 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b74 : ¬ v 74 := u7x1 (d15081 v h) (neg2 b78) b20 b109 b27 (neg2 b25) (neg2 b17)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b204 : ¬ v 204 := u10x6 (d15093 v h) b7 b201 (neg2 b78) b203 b44 (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b225)
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b240 : v 240 := u5x4 h.g37.c4790 b27 b132 b43 b204
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  have b95 : v 95 := u2x1 h.g31.c4004 (neg2 b238)
  have b87 : ¬ v 87 := u3x1 h.g32.c4010 (neg2 b238) b44
  have b75 : ¬ v 75 := u3x1 h.g32.c4007 (neg2 b238) b20
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15110 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 237 ∨ v 78 ∨ v 239 ∨ v 77 ∨ v 236 ∨ v 132 ∨ v 28 ∨ v 43 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b240 : v 240 := u5x4 h.g37.c4790 b27 b132 b43 b204
  have b79 : v 79 := u6x0 (d14898 v h) b78 (neg2 b6) (neg2 b59) b77 (neg2 b5)
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  exact u3x3 h.g32.c4008 (neg2 b238) (neg2 b79) b28

theorem d15111 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 110 ∨ v 109 ∨ v 28 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b202 : v 202 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u3x1 h.g29.c3775 (neg2 b202) b20
  have b79 : ¬ v 79 := u3x1 h.g29.c3776 (neg2 b202) b28
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d15112 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 202 ∨ v 78 ∨ v 203 ∨ v 239 ∨ v 77 ∨ v 236 ∨ v 200 ∨ v 132 ∨ v 28 ∨ v 20 ∨ v 43 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u12x12 (d15110 v h) b204 b237 b78 b239 b77 b236 b132 b28 b43 b27 (neg2 b5) (neg2 b6)

theorem d15113 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 74 ∨ v 78 ∨ ¬ v 80 ∨ v 77 ∨ v 236 ∨ v 132 ∨ v 109 ∨ v 44 ∨ v 28 ∨ v 20 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b237 : v 237 := u12x1 (d15110 v h) b204 b78 b239 b77 b236 b132 b28 b43 b27 (neg2 b5) (neg2 b6)
  have b79 : v 79 := u6x0 (d14898 v h) b78 (neg2 b6) (neg2 b59) b77 (neg2 b5)
  have b86 : ¬ v 86 := u3x1 h.g31.c4002 (neg2 b237) b44
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15114 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b8 : v 8 := u6x0 (d15096 v h) (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b77 : ¬ v 77 := u12x0 (d15102 v h) b7 b44 b28 b20 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b80 : v 80 := u6x0 (d15108 v h) (neg2 b3) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b78 : ¬ v 78 := u9x0 (d15109 v h) (neg2 b80) b7 (neg2 b8) (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b202 : ¬ v 202 := u5x0 (d15111 v h) b110 b109 b28 b20
  have b74 : ¬ v 74 := u15x0 (d15112 v h) b202 b78 b203 b239 b77 b236 b200 b132 b28 b20 b43 b27 (neg2 b5) (neg2 b6)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b204 : v 204 := u17x0 (d15113 v h) b74 b78 (neg2 b80) b77 b236 b132 b109 b44 b28 b20 b43 b27 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b201 : v 201 := u5x2 h.g29.c3788 (neg2 b204) b200 b202 b203
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b90 : v 90 := u2x1 h.g29.c3764 (neg2 b201)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b29 : ¬ v 29 := u7x0 (d15092 v h) b270 (neg2 b172) b269 (neg2 b3) (neg2 b25) (neg2 b17)
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b79 : ¬ v 79 := u5x3 h.g15.c1738 b27 b29 b74 (neg2 b80)
  exact u6x6 (d14898 v h) b79 b78 (neg2 b6) (neg2 b59) b77 (neg2 b5)

theorem d15115 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b71 : ¬ v 71 := u5x2 (d11164 v h) (neg2 b225) b334 b3 b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15116 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 236 ∨ v 128 ∨ v 28 ∨ v 44 ∨ v 204 ∨ v 155 ∨ v 154 ∨ v 26 ∨ v 237 ∨ v 129 ∨ v 168 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d15117 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 44 ∨ v 78 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  exact u4x4 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d15118 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 79 ∨ v 44 ∨ v 204 ∨ v 155 ∨ v 26 ∨ ¬ v 77 ∨ v 237 ∨ v 129 ∨ v 168 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  exact u13x13 (d15116 v h) (neg2 b79) b236 b128 b28 b44 b204 b155 b154 b26 b237 b129 b168 (neg2 b158)

theorem d15119 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 204 ∨ v 42 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 168 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 158 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u7x0 (d15117 v h) b44 b78 b80 b20 (neg2 b41) (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b28 : v 28 := u11x0 (d15118 v h) (neg2 b79) b44 b204 b155 b26 (neg2 b77) b237 b129 b168 (neg2 b158)
  have b7 : ¬ v 7 := u4x1 h.g0.c70 (neg2 b5) (neg2 b27) (neg2 b28)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b46 : v 46 := u5x2 h.g17.c2187 b42 b69 b71 (neg2 b88)
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  exact u5x5 h.g14.c1650 b26 (neg2 b77) b30 b31 b72

theorem d15120 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 166 ∨ v 130 ∨ v 238 ∨ v 236 ∨ v 164 ∨ v 128 ∨ v 204 ∨ v 8 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u10x10 (d12969 v h) b8 (neg2 b70) b167 b239 b204 b166 b238 b236 b164 b132

theorem d15121 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 236 ∨ v 164 ∨ v 128 ∨ v 28 ∨ v 204 ∨ ¬ v 18 ∨ v 154 ∨ v 26 ∨ ¬ v 27 ∨ v 8 ∨ v 261 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inl z))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b71 : v 71 := u8x3 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b72 b69 (neg2 b17) (neg2 b25)
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d15122 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 29 ∨ ¬ v 21 ∨ v 204 ∨ ¬ v 18 ∨ v 26 ∨ v 168 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  exact u4x4 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58) (neg2 b61)

theorem d15123 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 189 ∨ v 9 ∨ ¬ v 21 ∨ v 28 ∨ v 204 ∨ ¬ v 18 ∨ v 26 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b288 : v 288 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b244 : v 244 := u2x1 h.g47.c6652 (neg2 b288)
  have b240 : ¬ v 240 := u3x1 h.g47.c6656 (neg2 b288) b28
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b34 : v 34 := u5x1 h.g36.c4591 b26 (neg2 b158) b204 b240
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d15124 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 18 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : v 44 := u17x0 (d15119 v h) b204 b42 b26 (neg2 b27) (neg2 b77) b168 b8 b80 b20 (neg2 b158) b69 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b79 : ¬ v 79 := u18x0 (d15121 v h) b236 b164 b128 b28 b204 (neg2 b18) b154 b26 (neg2 b27) b8 b261 b69 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b288 : ¬ v 288 := u9x0 (d15123 v h) b189 b9 (neg2 b21) b28 b204 (neg2 b18) b26 b3
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  have b30 : v 30 := u3x2 h.g47.c6649 (neg2 b287) (neg2 b212)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b71 : ¬ v 71 := u5x2 (d11164 v h) (neg2 b225) b334 b3 b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  exact u5x5 h.g54.c7290 (neg2 b72) b361 b362 b363 b364

theorem d15125 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b204 : v 204 := u11x0 (d15124 v h) (neg2 b18) (neg2 b27) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u3x0 (d14562 v h) (neg2 b306) b261
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b29 : v 29 := u3x2 h.g45.c6516 (neg2 b271) (neg2 b208)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b23 : v 23 := u5x3 h.g13.c1505 b20 b21 (neg2 b74) b80
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  exact u4x4 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18) (neg2 b23)

theorem d15126 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 79 ∨ v 44 ∨ v 204 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 8 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b155 : v 155 := u11x4 (d15118 v h) b28 (neg2 b79) b44 b204 b26 (neg2 b77) b237 b129 b168 (neg2 b158)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : v 194 := u6x3 (d13966 v h) b46 b273 b12 b11 b2
  exact u3x3 h.g46.c6547 (neg2 b275) (neg2 b194) b2

theorem d15127 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 18 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d15129 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 236 ∨ v 164 ∨ v 128 ∨ v 28 ∨ v 18 ∨ v 204 ∨ v 106 ∨ v 26 ∨ v 8 ∨ v 112 ∨ v 20 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inl z))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b75 : ¬ v 75 := u5x3 h.g12.c1376 b18 b69 b22 b72
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d15130 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : ¬ v 74 := u10x0 (d15125 v h) (neg2 b27) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u11x1 (d15124 v h) b204 (neg2 b27) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : v 7 := u12x0 (d15127 v h) b18 b26 (neg2 b27) (neg2 b77) b8 b80 b69 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b79 : ¬ v 79 := u15x0 (d15129 v h) b236 b164 b128 b28 b18 b204 b106 b26 b8 b112 b20 b69 (neg2 b25) (neg2 b17)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b334 : v 334 := u5x1 (d11164 v h) (neg2 b225) (neg2 b71) b3 b12
  have b31 : v 31 := u5x3 h.g14.c1650 b26 (neg2 b77) b30 b72
  have b180 : v 180 := u2x1 h.g51.c7034 (neg2 b334)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  exact u3x3 (d12719 v h) (neg2 b180) b14 b261

theorem d15131 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b204 : v 204 := u10x0 (d15130 v h) (neg2 b27) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u3x0 (d14562 v h) (neg2 b306) b261
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b29 : v 29 := u3x2 h.g45.c6516 (neg2 b271) (neg2 b208)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b72 : ¬ v 72 := u5x0 (d11874 v h) b10 b1 b3 (neg2 b70)
  have b67 : v 67 := u6x1 (d14869 v h) b10 b3 (neg2 b5) (neg2 b6) (neg2 b225)
  exact u5x5 h.g9.c861 b2 b9 b11 (neg2 b67) b72

theorem d15132 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 78 ∨ v 204 ∨ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 20 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b74 : ¬ v 74 := u6x3 (d11500 v h) (neg2 b78) (neg2 b17) b27 b105 (neg2 b25)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b76 : v 76 := u5x4 h.g15.c1713 b27 (neg2 b77) b74 b31
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u10x10 (d12969 v h) b8 (neg2 b70) b167 b239 b204 b166 b238 b236 b164 b132

theorem d15133 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 204 ∨ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b28 : v 28 := u11x0 (d15132 v h) (neg2 b78) b204 b27 (neg2 b77) b8 b20 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c65 (neg2 b7) (neg2 b26) (neg2 b28)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b31 : v 31 := u5x3 h.g15.c1722 b27 (neg2 b77) (neg2 b78) b76
  have b33 : ¬ v 33 := u5x4 (d11387 v h) (neg2 b31) b76 b73 (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b72 : ¬ v 72 := u8x0 (d11865 v h) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b22 : v 22 := u5x2 h.g12.c1379 b18 b69 b23 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15134 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 28 ∨ v 204 ∨ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b71 : v 71 := u8x3 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b72 b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d15135 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 19 ∨ v 9 ∨ v 43 ∨ ¬ v 21 ∨ v 73 ∨ ¬ v 10 ∨ v 28 ∨ v 204 ∨ v 27 ∨ ¬ v 77 ∨ v 168 ∨ v 20 ∨ v 308 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b132 : v 132 := u8x0 (d15122 v h) b29 (neg2 b21) b204 (neg2 b18) b26 b168 (neg2 b158)
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b288 : ¬ v 288 := u9x0 (d15123 v h) b189 b9 (neg2 b21) b28 b204 (neg2 b18) b26 b3
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  have b30 : v 30 := u3x2 h.g47.c6649 (neg2 b287) (neg2 b212)
  have b199 : ¬ v 199 := u3x1 h.g47.c6647 (neg2 b287) b27
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b127 : ¬ v 127 := u3x1 h.g45.c6499 (neg2 b269) b27
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b235 : v 235 := u5x4 h.g42.c5606 b22 b127 b46 (neg2 b212)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d15136 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 204 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u9x0 (d15131 v h) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u13x0 (d15133 v h) b204 b27 (neg2 b77) b8 b80 b20 b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b79 : ¬ v 79 := u10x0 (d15134 v h) b28 b204 b27 (neg2 b77) b8 b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b44 : v 44 := u7x1 (d15117 v h) b79 b78 b80 b20 (neg2 b41) (neg2 b17)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b18 : ¬ v 18 := u18x0 (d15135 v h) b19 b9 b43 (neg2 b21) b73 (neg2 b10) b28 b204 b27 (neg2 b77) b168 b20 b308 b3 (neg2 b41) (neg2 b25) (neg2 b17)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u7x4 (d11318 v h) b74 b43 (neg2 b41) b27 b73 (neg2 b25)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u10x10 (d12969 v h) b8 (neg2 b70) b167 b239 b204 b166 b238 b236 b164 b132

theorem d15138 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 236 ∨ v 239 ∨ ¬ v 18 ∨ v 204 ∨ v 8 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : ¬ v 33 := u7x6 (d11317 v h) (neg2 b18) b204 b240 (neg2 b158) (neg2 b17) (neg2 b25)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d15139 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  exact u5x5 (d14985 v h) b30 (neg2 b79) b22 (neg2 b77) b27

theorem d15140 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b27 : ¬ v 27 := u9x0 (d15131 v h) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : ¬ v 78 := u13x0 (d15133 v h) b204 b27 (neg2 b77) b8 b80 b20 b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : v 28 := u10x0 (d15136 v h) b204 (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b41)
  have b79 : v 79 := u7x0 (d15117 v h) b44 b78 b80 b20 (neg2 b41) (neg2 b17)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b71 : v 71 := u5x3 h.g17.c2187 b42 b69 b46 (neg2 b88)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b236 : v 236 := u9x1 (d15138 v h) (neg2 b71) b239 (neg2 b18) b204 b8 b3 (neg2 b25) (neg2 b225)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b93 : v 93 := u2x1 h.g31.c3988 (neg2 b236)
  have b73 : ¬ v 73 := u3x1 h.g31.c3991 (neg2 b236) b20
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  exact u4x4 (d11564 v h) (neg2 b57) b73 (neg2 b33) (neg2 b25)

theorem d15141 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 28 ∨ ¬ v 29 ∨ v 11 ∨ v 2 ∨ ¬ v 12 ∨ ¬ v 204 ∨ v 27 ∨ ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b76 : ¬ v 76 := u3x1 h.g29.c3783 (neg2 b203) b20
  have b72 : ¬ v 72 := u3x1 h.g29.c3782 (neg2 b203) b8
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b71 : v 71 := u5x3 h.g9.c804 b2 b69 b11 b72
  have b10 : ¬ v 10 := u4x0 h.g3.c247 (neg2 b12) (neg2 b29) (neg2 b30)
  exact u5x5 h.g12.c1258 b8 b10 (neg2 b70) (neg2 b71) b80

theorem d15142 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 4 ∨ v 8 ∨ v 80 ∨ v 20 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : v 78 := u5x2 h.g13.c1490 b20 b21 b79 b80
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d15143 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u9x0 (d15131 v h) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b204 : v 204 := u9x0 (d15140 v h) (neg2 b77) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u3x0 (d14562 v h) (neg2 b306) b261
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b29 : v 29 := u3x2 h.g45.c6516 (neg2 b271) (neg2 b208)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b79 : v 79 := u8x0 (d15142 v h) b21 (neg2 b29) (neg2 b4) b8 b80 b20 b101
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b28 : v 28 := u13x1 (d15141 v h) (neg2 b79) (neg2 b29) b11 b2 (neg2 b12) (neg2 b204) b27 (neg2 b77) b8 b80 b20 b69
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b44 : ¬ v 44 := u4x3 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b41)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1505 b20 b21 (neg2 b74) b80
  exact u4x4 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41) (neg2 b47)

theorem d15144 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 79 ∨ v 71 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  exact u8x8 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)

theorem d15145 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 29 ∨ ¬ v 10 ∨ v 31 ∨ v 204 ∨ ¬ v 14 ∨ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  have b39 : v 39 := u5x1 h.g44.c6045 b31 b168 b204 b240
  exact u4x4 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37) (neg2 b39)

theorem d15146 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 23 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 14 ∨ ¬ v 79 ∨ v 71 ∨ v 308 ∨ v 364 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b18) (neg2 b23)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b72 : v 72 := u9x0 (d15144 v h) (neg2 b18) b26 (neg2 b79) b71 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b220 : v 220 := u2x1 h.g54.c7274 (neg2 b363)
  have b12 : v 12 := u3x2 h.g54.c7280 (neg2 b363) (neg2 b212)
  have b16 : v 16 := u3x2 h.g48.c6817 (neg2 b307) (neg2 b220)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  exact u5x5 h.g14.c1622 b26 b69 b30 (neg2 b79) b32

theorem d15147 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 204 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u8x0 (d15143 v h) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b79 : v 79 := u5x3 h.g11.c1201 b8 b77 (neg2 b70) b80
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b31 : ¬ v 31 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b27)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b18 : ¬ v 18 := u14x0 (d15146 v h) (neg2 b23) b26 (neg2 b27) (neg2 b14) (neg2 b79) b71 b308 b364 b3 (neg2 b41) (neg2 b25) (neg2 b6) (neg2 b17)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b240 : v 240 := u7x0 (d15145 v h) b29 (neg2 b10) b31 b204 (neg2 b14) b168
  have b236 : ¬ v 236 := u3x0 h.g31.c3991 (neg2 b73) b20
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d15148 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 166 ∨ v 130 ∨ v 238 ∨ v 27 ∨ v 204 ∨ v 107 ∨ v 71 ∨ v 8 ∨ v 20 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b236 : ¬ v 236 := u3x0 h.g31.c3991 (neg2 b73) b20
  have b164 : ¬ v 164 := u3x0 h.g26.c3527 (neg2 b73) b20
  have b128 : ¬ v 128 := u3x0 h.g24.c3295 (neg2 b73) b20
  have b72 : ¬ v 72 := u10x0 (d15120 v h) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15149 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 27 ∨ v 204 ∨ ¬ v 14 ∨ v 77 ∨ v 168 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b59 : v 59 := u5x4 h.g38.c4828 b27 b35 b168 b204
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d15150 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 78 ∨ v 27 ∨ v 204 ∨ v 107 ∨ ¬ v 79 ∨ v 71 ∨ v 8 ∨ v 20 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  exact u14x14 (d15148 v h) (neg2 b78) b166 b130 b238 b27 b204 b107 b71 b8 b20 b69 (neg2 b41) (neg2 b25) (neg2 b17)

theorem d15151 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u8x0 (d15143 v h) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b79 : v 79 := u5x3 h.g11.c1201 b8 b77 (neg2 b70) b80
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u9x0 (d15147 v h) b204 b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : v 78 := u9x0 (d15149 v h) b27 b204 (neg2 b14) b77 b168 b80 (neg2 b5) (neg2 b6)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b28 : v 28 := u13x0 (d15150 v h) (neg2 b78) b27 b204 b107 (neg2 b79) b71 b8 b20 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b46 : v 46 := u5x2 h.g17.c2187 b42 b69 b71 (neg2 b88)
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b72 : v 72 := u5x4 h.g12.c1373 b18 b69 b22 b71
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d15152 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b77 : ¬ v 77 := u8x0 (d15143 v h) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b204 : v 204 := u8x0 (d15151 v h) b8 b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b72 : v 72 := u5x4 h.g9.c804 b2 b69 b11 b71
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b362 : v 362 := u5x2 h.g54.c7290 (neg2 b72) b361 b363 b364
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u2x2 h.g54.c7266 (neg2 b362) b184

theorem d15153 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 77 ∨ v 7 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b79 : v 79 := u4x2 (d7898 v h) b80 b78 b7
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b10 : v 10 := u6x0 (d14869 v h) b67 b3 (neg2 b5) (neg2 b6) (neg2 b225)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b249 : ¬ v 249 := u3x0 h.g32.c4075 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b71 : ¬ v 71 := u5x2 (d11164 v h) (neg2 b225) b334 b3 b12
  have b18 : v 18 := u5x0 h.g12.c1373 b69 b22 b71 b72
  exact u9x9 (d15144 v h) b72 (neg2 b18) b26 (neg2 b79) b71 b69 (neg2 b41) (neg2 b25) (neg2 b17)

theorem d15154 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 271 ∨ v 27 ∨ ¬ v 77 ∨ v 7 ∨ v 80 ∨ ¬ v 158 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b47 : v 47 := u5x3 h.g17.c2193 b42 b69 b46 (neg2 b88)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d15155 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ ¬ v 75 ∨ v 18 ∨ v 42 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15156 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 107 ∨ ¬ v 26 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b72 : v 72 := u8x0 (d15155 v h) b71 (neg2 b75) b18 b42 b69 (neg2 b41) (neg2 b17)
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b362 : v 362 := u5x2 h.g54.c7290 (neg2 b72) b361 b363 b364
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b184 : v 184 := u2x1 h.g54.c7266 (neg2 b362)
  have b4 : v 4 := u3x2 h.g54.c7268 (neg2 b362) (neg2 b158)
  have b33 : v 33 := u8x7 (d11865 v h) (neg2 b72) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b58 : v 58 := u5x4 h.g35.c4440 b2 b34 b42 b189
  exact u8x8 (d11976 v h) (neg2 b35) (neg2 b11) (neg2 b59) (neg2 b5) (neg2 b58) b69 b40 b71

theorem d15157 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 77 ∨ v 7 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u8x0 (d15153 v h) (neg2 b77) b7 b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : v 78 := u4x1 (d7898 v h) b80 b79 b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b71 : v 71 := u8x0 (d15156 v h) (neg2 b107) (neg2 b26) (neg2 b11) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b180 : v 180 := u2x1 h.g51.c7034 (neg2 b334)
  have b4 : v 4 := u3x2 h.g51.c7036 (neg2 b334) (neg2 b158)
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b76 : v 76 := u5x4 h.g15.c1722 b27 (neg2 b77) (neg2 b78) b31
  exact u6x6 (d12146 v h) b18 b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)

theorem d15158 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 7 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u8x0 (d15153 v h) (neg2 b77) b7 b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b79 : v 79 := u8x0 (d15157 v h) (neg2 b77) b7 b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b271 : v 271 := u12x1 (d15154 v h) (neg2 b79) b27 (neg2 b77) b7 b80 (neg2 b158) b69 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b307 : v 307 := u4x1 (d14555 v h) (neg2 b225) b275 b3
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b216 : ¬ v 216 := u3x1 h.g48.c6816 (neg2 b307) b14
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g17.c2187 b42 b69 b46 b71 (neg2 b88)

theorem d15159 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 45 ∨ v 29 ∨ ¬ v 10 ∨ v 14 ∨ v 31 ∨ v 47 ∨ ¬ v 13 ∨ v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 308 ∨ v 305 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b230 : ¬ v 230 := u5x4 h.g36.c4538 b26 b132 (neg2 b158) b204
  have b63 : v 63 := u5x4 h.g43.c6011 b31 b132 b47 b204
  have b61 : v 61 := u5x4 h.g41.c5361 b29 b132 b45 b204
  have b2 : ¬ v 2 := u4x0 h.g2.c180 (neg2 b13) (neg2 b58) (neg2 b63)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d15160 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b8 : v 8 := u7x0 (d15152 v h) b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u7x0 (d15158 v h) b7 b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b10 : v 10 := u6x0 (d14869 v h) b67 b3 (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b45 : ¬ v 45 := u4x3 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b44)
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b204 : v 204 := u13x0 (d15159 v h) b45 b29 (neg2 b10) b14 b31 b47 (neg2 b13) b26 b132 (neg2 b158) b308 b305
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b307 : v 307 := u4x1 (d14555 v h) (neg2 b225) b275 b3
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b216 : ¬ v 216 := u3x1 h.g48.c6816 (neg2 b307) b14
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b76 : v 76 := u5x4 h.g18.c2309 b43 b45 b74 b47
  exact u5x5 h.g12.c1374 b18 b69 b22 b71 (neg2 b76)

theorem d15161 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ v 18 ∨ v 42 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d15162 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 79 ∨ v 155 ∨ ¬ v 78 ∨ v 27 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d15163 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 78 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u8x0 (d15162 v h) (neg2 b79) b155 (neg2 b78) b27 b3 (neg2 b25) (neg2 b225)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b50 : v 50 := u5x3 h.g35.c4527 b18 b34 b42 b58
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d15164 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 204 ∨ v 27 ∨ v 77 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b43 : ¬ v 43 := u7x0 (d14860 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  exact u5x5 h.g37.c4792 b27 b132 b43 b204 b59

theorem d15165 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u7x0 (d15160 v h) b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u7x0 (d15152 v h) b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u7x0 (d15158 v h) b7 b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : v 79 := u8x0 (d15164 v h) b204 b27 b77 (neg2 b8) b80 (neg2 b5) (neg2 b6)
  have b78 : ¬ v 78 := u7x1 (d15163 v h) (neg2 b79) b27 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b63 : v 63 := u5x4 h.g43.c6011 b31 b132 b47 b204
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b59 : ¬ v 59 := u4x2 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b63)
  exact u5x5 h.g37.c4792 b27 b132 b43 b204 b59

theorem d15166 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u7x0 (d15152 v h) b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b77 : ¬ v 77 := u7x0 (d15158 v h) b7 b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d15160 v h) b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b204 : v 204 := u7x0 (d15165 v h) b80 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b307 : v 307 := u4x1 (d14555 v h) (neg2 b225) b275 b3
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b79 : v 79 := u5x3 h.g13.c1454 b20 b77 b22 b80
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b78 : ¬ v 78 := u7x1 (d15163 v h) (neg2 b79) b27 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b216 : ¬ v 216 := u3x1 h.g46.c6518 (neg2 b271) b31
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b44)
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b76 : v 76 := u5x4 h.g18.c2327 b43 b45 b46 b47
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g12.c1374 b18 b69 b22 b71 (neg2 b76)

theorem d15167 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 27 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1648 b26 (neg2 b77) (neg2 b79) (neg2 b80)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : v 194 := u6x3 (d13966 v h) b46 b273 b12 b11 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6547 (neg2 b275) (neg2 b194) b2

theorem d15168 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 18 ∨ v 8 ∨ v 111 ∨ ¬ v 77 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 80 ∨ v 20 ∨ v 261 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b112 : ¬ v 112 := u3x0 h.g22.c3186 (neg2 b72) b8
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b75 : ¬ v 75 := u7x5 (d11173 v h) b22 b18 b11 b176 b69 b12
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  exact u5x5 h.g18.c2251 b43 b73 b74 b75 b48

theorem d15169 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 204 ∨ v 79 ∨ v 78 ∨ v 20 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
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
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b24 : v 24 := u5x4 h.g13.c1465 b20 (neg2 b73) b78 b79
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b57)
  exact u5x5 h.g45.c6390 b32 b40 b48 b204 b64

theorem d15170 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 8 ∨ v 111 ∨ ¬ v 77 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 80 ∨ v 20 ∨ v 308 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b18 : v 18 := u16x1 (d15168 v h) b71 b8 b111 (neg2 b77) b26 (neg2 b27) (neg2 b80) b20 b261 b69 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b210 : v 210 := u4x2 h.g30.c3838 (neg2 b212) b209 b211
  exact u3x3 h.g29.c3828 (neg2 b210) (neg2 b87) b46

theorem d15171 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 77 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u8x0 (d15167 v h) (neg2 b77) (neg2 b27) (neg2 b80) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b71 : v 71 := u15x0 (d15170 v h) b8 b111 (neg2 b77) b26 (neg2 b27) (neg2 b80) b20 b308 b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b204 : v 204 := u9x1 (d15169 v h) (neg2 b71) b79 b78 b20 b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b28 : v 28 := u6x0 (d15065 v h) b201 b202 (neg2 b80) (neg2 b77) (neg2 b204)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c70 (neg2 b5) (neg2 b27) (neg2 b28)
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d15172 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b79 : ¬ v 79 := u8x0 (d15167 v h) (neg2 b77) (neg2 b27) (neg2 b80) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u8x0 (d15171 v h) (neg2 b77) (neg2 b27) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b202 : ¬ v 202 := u5x0 (d15111 v h) b110 b109 b28 b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b44 : ¬ v 44 := u4x3 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42)
  have b201 : ¬ v 201 := u3x0 h.g29.c3770 (neg2 b86) b44
  have b237 : ¬ v 237 := u3x0 h.g31.c4002 (neg2 b86) b44
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d15173 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 17 ∨ v 71 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u9x1 (d15144 v h) b72 b26 (neg2 b79) b71 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  exact u7x7 (d12372 v h) b72 b18 b71 b26 b69 (neg2 b17) (neg2 b25)

theorem d15174 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x2 (d11164 v h) (neg2 b225) b334 b3 b12
  exact u8x8 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)

theorem d15175 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u6x0 (d15115 v h) (neg2 b27) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u7x0 (d15172 v h) (neg2 b27) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b79 : ¬ v 79 := u7x0 (d15174 v h) (neg2 b27) (neg2 b80) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b95 : ¬ v 95 := u7x2 (d14921 v h) b78 b79 b111 b77 (neg2 b5) (neg2 b6)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b116 : v 116 := u8x1 (d12330 v h) b35 b59 (neg2 b27) (neg2 b107) b114 b153 (neg2 b25)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b60 : v 60 := u5x0 h.g21.c2981 b77 b78 b79 (neg2 b96)
  exact u4x4 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57) (neg2 b60)

theorem d15176 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b19 : v 19 := u7x4 (d15025 v h) (neg2 b79) (neg2 b77) (neg2 b80) b27 (neg2 b25) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b74 : v 74 := u5x2 h.g15.c1711 b27 (neg2 b77) (neg2 b79) (neg2 b80)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  exact u9x9 (d12349 v h) (neg2 b18) (neg2 b19) (neg2 b79) (neg2 b80) (neg2 b5) b155 (neg2 b158) (neg2 b17) (neg2 b25)

theorem d15177 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 154 ∨ ¬ v 29 ∨ v 155 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d15178 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u8x0 (d15177 v h) b154 (neg2 b29) b155 (neg2 b26) b3 (neg2 b25) (neg2 b225)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d15179 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 111 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  exact u4x4 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57) (neg2 b60)

theorem d15180 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b27 : ¬ v 27 := u6x0 (d15175 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b78 : ¬ v 78 := u7x1 (d15163 v h) (neg2 b79) b27 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u8x0 (d15176 v h) (neg2 b79) b27 (neg2 b80) b3 (neg2 b25) (neg2 b5) (neg2 b17)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b26 : ¬ v 26 := u8x0 (d15178 v h) (neg2 b79) b27 (neg2 b80) b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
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
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b23 : ¬ v 23 := u8x0 (d14845 v h) (neg2 b57) (neg2 b33) (neg2 b96) (neg2 b84) b78 b77 (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1489 b20 (neg2 b73) b22 b23
  have b18 : v 18 := u5x0 h.g12.c1379 b69 b22 b23 b72
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b47 : v 47 := u5x3 h.g17.c2194 b42 b69 b46 b48
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  exact u4x4 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d15181 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 80 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b75 : v 75 := u5x3 h.g15.c1708 b27 (neg2 b77) b74 (neg2 b80)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b72 : v 72 := u5x4 h.g17.c2192 b42 b69 b46 b47
  have b48 : v 48 := u5x4 h.g17.c2194 b42 b69 b46 b47
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b22 : v 22 := u5x2 h.g12.c1378 b18 b69 (neg2 b75) b24
  have b33 : v 33 := u8x7 (d11865 v h) (neg2 b72) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g7.c623 (neg2 b33) (neg2 b41) (neg2 b48)
  exact u5x5 h.g15.c1866 b34 b69 b38 (neg2 b83) b40

theorem d15182 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 26 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u6x0 (d15175 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u10x0 (d15181 v h) (neg2 b26) b27 (neg2 b80) b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b79 : ¬ v 79 := u6x0 (d15180 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b78 : v 78 := u7x0 (d14921 v h) b79 (neg2 b95) b111 b77 (neg2 b5) (neg2 b6)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b43 : ¬ v 43 := u15x0 (d14870 v h) (neg2 b41) b198 b160 b124 b196 b234 b162 b106 b126 (neg2 b57) (neg2 b33) (neg2 b95) (neg2 b83) (neg2 b17)
  have b199 : v 199 := u5x3 h.g35.c4512 b18 b34 (neg2 b158) b58
  have b240 : v 240 := u5x4 h.g37.c4793 b27 b132 b43 (neg2 b199)
  have b59 : v 59 := u5x4 h.g37.c4795 b27 b132 b43 (neg2 b199)
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b283 : v 283 := u5x3 h.g47.c6627 (neg2 b73) b281 b282 b284
  exact u3x3 h.g47.c6614 (neg2 b283) (neg2 b199) b19

theorem d15183 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b27 : ¬ v 27 := u6x0 (d15175 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b72 : ¬ v 72 := u7x0 (d15182 v h) (neg2 b26) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b75 : ¬ v 75 := u6x2 (d12310 v h) b18 b157 b155 (neg2 b158) (neg2 b73)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d15184 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 30 ∨ v 71 ∨ v 105 ∨ v 46 ∨ v 26 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b33 : v 33 := u8x7 (d11865 v h) (neg2 b72) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107)
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  exact u5x5 h.g15.c1863 b34 b69 b38 b71 b40

theorem d15185 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 77 ∨ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b26 : ¬ v 26 := u6x0 (d15183 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b27 : ¬ v 27 := u6x0 (d15175 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b18 : v 18 := u12x0 (d15184 v h) (neg2 b30) b71 b105 b46 b26 b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d15186 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 110 ∨ v 111 ∨ v 20 ∨ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b109 : ¬ v 109 := u3x0 h.g22.c3163 (neg2 b73) b20
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b36 : v 36 := u3x2 h.g22.c3188 (neg2 b112) (neg2 b84)
  have b60 : v 60 := u3x2 h.g23.c3191 (neg2 b112) (neg2 b96)
  exact u4x4 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57) (neg2 b60)

theorem d15187 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b80 : v 80 := u6x0 (d15166 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d15180 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u6x0 (d15183 v h) b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b71 : ¬ v 71 := u7x0 (d15186 v h) b110 b111 b20 b3 (neg2 b25) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b77 : ¬ v 77 := u7x1 (d15185 v h) b71 b20 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b95 : ¬ v 95 := u7x2 (d14921 v h) b78 b79 b111 b77 (neg2 b5) (neg2 b6)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b18 : ¬ v 18 := u4x1 h.g5.c421 (neg2 b17) (neg2 b41) (neg2 b42)
  have b72 : ¬ v 72 := u3x1 h.g30.c3915 (neg2 b224) b3
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d15188 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b27 : ¬ v 27 := u6x1 (d15115 v h) (neg2 b26) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b7 : v 7 := u7x1 (d15158 v h) (neg2 b77) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b85 : ¬ v 85 := u3x1 h.g22.c3165 (neg2 b109) b44
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : v 46 := u5x2 h.g17.c2193 b42 b69 b47 (neg2 b88)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b24 : v 24 := u5x4 h.g12.c1378 b18 b69 b22 (neg2 b75)
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b33 : v 33 := u8x7 (d11865 v h) (neg2 b72) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g7.c621 (neg2 b33) (neg2 b41) (neg2 b46)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  exact u5x5 h.g15.c1863 b34 b69 b38 b71 b40

theorem d15189 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b77 : ¬ v 77 := u7x0 (d15188 v h) (neg2 b26) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b27 : ¬ v 27 := u6x1 (d15115 v h) (neg2 b26) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b78 : ¬ v 78 := u7x1 (d15163 v h) (neg2 b79) b27 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u4x0 (d15179 v h) (neg2 b111) b3 (neg2 b225)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b22 : v 22 := u5x2 h.g12.c1379 b18 b69 b23 b72
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b12 : ¬ v 12 := u4x1 h.g2.c216 (neg2 b8) (neg2 b20) (neg2 b22)
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b334 : v 334 := u5x1 (d11164 v h) (neg2 b225) (neg2 b71) b3 b12
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : v 4 := u3x2 h.g51.c7036 (neg2 b334) (neg2 b158)
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d15190 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u6x1 (d15115 v h) (neg2 b26) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15188 v h) (neg2 b26) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u7x0 (d15189 v h) (neg2 b26) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b43 : ¬ v 43 := u7x0 (d14860 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b51 : v 51 := u5x3 h.g37.c4798 b27 b132 b43 b59
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15191 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 8 ∨ ¬ v 77 ∨ ¬ v 27 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b204 : v 204 := u11x3 (d15126 v h) b28 (neg2 b79) b44 (neg2 b27) (neg2 b77) b8 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b72 : ¬ v 72 := u3x1 h.g29.c3782 (neg2 b203) b8
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  exact u3x3 (d12730 v h) (neg2 b176) b12 b261

theorem d15192 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 79 ∨ v 78 ∨ v 80 ∨ ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x1 h.g7.c620 (neg2 b33) (neg2 b41) (neg2 b45)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d15193 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 33 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d15194 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15190 v h) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b7 : v 7 := u7x1 (d15158 v h) (neg2 b77) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b79 : ¬ v 79 := u9x0 (d15191 v h) b8 (neg2 b77) (neg2 b27) b26 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b33 : ¬ v 33 := u7x0 (d15192 v h) b79 b78 b80 (neg2 b20) (neg2 b41) (neg2 b17)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b71 : v 71 := u10x0 (d12378 v h) (neg2 b20) (neg2 b7) b72 b26 (neg2 b27) (neg2 b5) b69 (neg2 b17) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d15195 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15190 v h) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u7x0 (d15194 v h) (neg2 b27) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b79 : v 79 := u5x3 h.g18.c2330 b44 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b72 : ¬ v 72 := u4x0 (d15179 v h) (neg2 b111) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b18 : v 18 := u5x0 h.g12.c1379 b69 b22 b23 b72
  have b334 : v 334 := u5x1 (d11164 v h) (neg2 b225) (neg2 b71) b3 b12
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  exact u3x3 h.g51.c7036 (neg2 b334) (neg2 b158) b4

theorem d15196 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 8 ∨ ¬ v 77 ∨ v 27 ∨ v 26 ∨ v 44 ∨ v 28 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b204 : v 204 := u10x2 (d15134 v h) (neg2 b79) b28 b27 (neg2 b77) b8 b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b88 : ¬ v 88 := u3x1 h.g29.c3786 (neg2 b203) b44
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d15197 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ ¬ v 77 ∨ v 26 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b18 : ¬ v 18 := u8x1 (d12365 v h) (neg2 b41) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  exact u7x7 (d12372 v h) b72 b18 b71 b26 b69 (neg2 b17) (neg2 b25)

theorem d15198 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b27 : ¬ v 27 := u6x0 (d15195 v h) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u6x0 (d15190 v h) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b7 : v 7 := u7x1 (d15158 v h) (neg2 b77) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b79 : ¬ v 79 := u11x0 (d15196 v h) b8 (neg2 b77) b27 b26 b44 b28 b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b33 : ¬ v 33 := u7x0 (d15192 v h) b79 b78 b80 (neg2 b20) (neg2 b41) (neg2 b17)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b71 : v 71 := u8x0 (d15197 v h) b72 (neg2 b77) b26 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

end Cached8101.EightSquare
