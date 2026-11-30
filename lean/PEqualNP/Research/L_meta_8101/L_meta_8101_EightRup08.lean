import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup07

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10016 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 273 ∨ ¬ v 34 ∨ ¬ v 20 ∨ v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b6 : v 6 := u10x1 (d9903 v h) b43 b204 b4 b230 b240 b132 b273 (neg2 b127) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b248 : ¬ v 248 := u17x0 (d10014 v h) b9 b11 (neg2 b6) (neg2 b27) b204 b273 (neg2 b34) b306 b362 b334 b36 b3 b240 b7 (neg2 b168) b2
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b49 : v 49 := u10x1 (d10013 v h) b248 b323 (neg2 b20) b36 b3 b7 (neg2 b168) (neg2 b18) b2
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b50 : v 50 := u15x0 (d10015 v h) (neg2 b276) b379 b351 (neg2 b49) b9 (neg2 b41) b11 b204 (neg2 b34) b306 b3 b240 b132 b2
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  exact u18x18 (d9967 v h) (neg2 b276) b352 b380 b9 b11 b306 (neg2 b41) (neg2 b26) b204 b153 b3 b240 b379 b351 (neg2 b49) b132 (neg2 b34) (neg2 b70)

theorem d10017 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u15x0 (d10016 v h) b273 (neg2 b34) (neg2 b20) b36 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b225 : v 225 := u5x4 h.g38.c4920 b7 b36 (neg2 b168) (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b163 : v 163 := u4x1 (d7993 v h) b235 b199 b17
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  exact u14x14 (d9972 v h) b43 (neg2 b26) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 b51 b7 (neg2 b34) (neg2 b127) b2

theorem d10018 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 9 ∨ ¬ v 127 ∨ v 43 ∨ v 240 ∨ ¬ v 5 ∨ v 132 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : ¬ v 41 := u8x4 (d9846 v h) (neg2 b9) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d10019 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 4 ∨ v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b204 : v 204 := u8x0 (d10018 v h) (neg2 b9) (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4920 b7 b36 (neg2 b168) (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5224 b10 (neg2 b136) b45 b194 b230

theorem d10020 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 34 ∨ ¬ v 20 ∨ v 36 ∨ v 153 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u5x3 h.g34.c4426 b2 b34 b153 b225
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  exact u4x4 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d10021 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b136 : ¬ v 136 := u12x0 (d10019 v h) b4 b36 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : ¬ v 34 := u14x1 (d10017 v h) b273 b36 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b225 : v 225 := u9x0 (d10020 v h) b34 (neg2 b20) b36 b153 b7 (neg2 b168) (neg2 b18) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d10022 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 323 ∨ v 204 ∨ v 20 ∨ ¬ v 34 ∨ v 273 ∨ ¬ v 36 ∨ ¬ v 127 ∨ v 230 ∨ v 3 ∨ v 240 ∨ v 7 ∨ ¬ v 168 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : ¬ v 163 := u10x3 (d9884 v h) b204 b240 b20 b49 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b225 : v 225 := u19x6 (d9902 v h) b3 b204 b306 b342 b370 b20 b230 (neg2 b26) b240 b163 b49 b7 b273 (neg2 b17) (neg2 b34) (neg2 b127) b199 (neg2 b1)
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b50 : ¬ v 50 := u4x2 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b52)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  exact u6x6 (d9029 v h) (neg2 b158) b90 b381 b353 b49 b50

theorem d10023 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 34 ∨ v 273 ∨ ¬ v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b6 : v 6 := u10x1 (d9903 v h) b43 b204 b4 b230 b240 b132 b273 (neg2 b127) (neg2 b1)
  have b9 : ¬ v 9 := u8x1 (d10018 v h) b204 (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b49 : v 49 := u15x0 (d10022 v h) b323 b204 b20 (neg2 b34) b273 (neg2 b36) (neg2 b127) b230 b3 b240 b7 (neg2 b168) b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b276 : ¬ v 276 := u15x1 (d10015 v h) b50 b379 b351 (neg2 b49) b9 (neg2 b41) b11 b204 (neg2 b34) b306 b3 b240 b132 b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d10024 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 189 ∨ ¬ v 6 ∨ v 49 ∨ ¬ v 244 ∨ ¬ v 204 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b51 : v 51 := u14x9 (d9972 v h) b43 (neg2 b26) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 b7 (neg2 b34) (neg2 b127) b2
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b9 : v 9 := u5x0 h.g39.c5153 b37 b153 b189 (neg2 b244)
  exact u4x4 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51) (neg2 b53)

theorem d10025 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 6 ∨ v 49 ∨ ¬ v 244 ∨ ¬ v 204 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : ¬ v 26 := u19x0 (d10024 v h) b189 (neg2 b6) b49 (neg2 b244) (neg2 b204) (neg2 b17) (neg2 b34) (neg2 b36) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) b2
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b21 : ¬ v 21 := u4x1 h.g5.c458 (neg2 b18) (neg2 b50) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b45 : v 45 := u5x2 h.g41.c5332 b21 b37 b199 b235
  have b9 : v 9 := u5x0 h.g39.c5153 b37 b153 b189 (neg2 b244)
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d10026 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 49 ∨ ¬ v 276 ∨ ¬ v 204 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b189 : v 189 := u17x0 (d10025 v h) (neg2 b6) b49 (neg2 b244) (neg2 b204) (neg2 b34) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u9x9 (d9154 v h) b12 b46 (neg2 b248) b363 b335 b362 b334 b3 b42

theorem d10027 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 34 ∨ v 273 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b204 : v 204 := u15x0 (d10023 v h) (neg2 b34) b273 (neg2 b36) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b6 : ¬ v 6 := u16x0 (d10026 v h) b49 (neg2 b276) (neg2 b204) (neg2 b34) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  have b51 : v 51 := u5x3 h.g37.c4742 b6 (neg2 b127) b43 b230
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b11 : v 11 := u6x1 (d10001 v h) (neg2 b194) b305 b4 b273 b2
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b38 : v 38 := u5x1 h.g42.c5646 b22 b163 b54 (neg2 b248)
  have b12 : v 12 := u9x0 (d9154 v h) b46 (neg2 b248) b363 b335 b362 b334 b3 b42
  exact u4x4 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36) (neg2 b38)

theorem d10028 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 273 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b204 : v 204 := u15x0 (d10023 v h) (neg2 b34) b273 (neg2 b36) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b49 : v 49 := u14x0 (d10027 v h) (neg2 b34) b273 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  exact u14x14 (d9972 v h) b43 (neg2 b26) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 b51 b7 (neg2 b34) (neg2 b127) b2

theorem d10029 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 225 ∨ v 49 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  exact u6x6 (d9029 v h) (neg2 b158) b90 b381 b353 b49 b50

theorem d10030 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 17 ∨ v 163 ∨ ¬ v 45 ∨ ¬ v 37 ∨ ¬ v 41 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d10031 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 45 ∨ ¬ v 37 ∨ ¬ v 225 ∨ ¬ v 212 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 204 ∨ v 230 ∨ v 240 ∨ v 132 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u6x4 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) b49
  have b17 : v 17 := u4x2 (d7999 v h) b49 b235 b163
  have b46 : ¬ v 46 := u8x0 (d10030 v h) (neg2 b17) b163 (neg2 b45) (neg2 b37) (neg2 b41) b235 b199
  have b30 : v 30 := u5x0 h.g42.c5684 b132 b46 b204 b240
  have b12 : v 12 := u5x0 h.g41.c5525 b122 b46 (neg2 b212) b230
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d10032 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 49 ∨ ¬ v 41 ∨ v 11 ∨ v 9 ∨ v 204 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ v 132 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b53 : ¬ v 53 := u4x3 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b52)
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b6 : ¬ v 6 := u16x0 (d10031 v h) (neg2 b45) (neg2 b37) (neg2 b225) (neg2 b212) b49 (neg2 b41) (neg2 b27) b204 b230 b240 b132 (neg2 b168) b235 b199 b122
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  exact u5x5 h.g37.c4742 b6 (neg2 b127) b43 b51 b230

theorem d10033 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 11 ∨ v 25 ∨ v 306 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 34 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 7 ∨ ¬ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b372 : ¬ v 372 := u3x0 h.g54.c7354 (neg2 b248) b30
  have b344 : ¬ v 344 := u3x0 h.g52.c7122 (neg2 b248) b30
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d10034 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 353 ∨ v 381 ∨ ¬ v 212 ∨ v 379 ∨ v 351 ∨ v 209 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d10035 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 273 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : ¬ v 34 := u13x0 (d10028 v h) b273 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b9 : ¬ v 9 := u8x1 (d10018 v h) b204 (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b275 : ¬ v 275 := u14x0 (d10033 v h) b11 b25 b306 (neg2 b27) (neg2 b26) b34 (neg2 b127) b43 b230 b3 b7 (neg2 b168) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b49 : v 49 := u18x1 (d10032 v h) (neg2 b276) (neg2 b41) b11 b9 b204 b34 (neg2 b36) (neg2 b127) b43 b230 b3 b240 b132 (neg2 b168) b235 b199 b2
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b53 : ¬ v 53 := u4x3 h.g8.c704 (neg2 b41) (neg2 b45) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  have b50 : v 50 := u8x0 (d10034 v h) b353 b381 (neg2 b212) b379 b351 b209 (neg2 b158)
  have b17 : ¬ v 17 := u4x0 h.g5.c449 (neg2 b18) (neg2 b49) (neg2 b50)
  have b163 : v 163 := u4x1 (d7993 v h) b235 b199 b17
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d10036 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 6 ∨ v 49 ∨ ¬ v 204 ∨ v 34 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b163 : ¬ v 163 := u6x4 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) b49
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b17 : v 17 := u4x2 (d7999 v h) b49 b235 b163
  have b60 : ¬ v 60 := u4x3 h.g9.c765 (neg2 b50) (neg2 b52) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d10037 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  exact u5x5 h.g42.c5648 b22 b38 (neg2 b176) b199 b235

theorem d10038 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 49 ∨ ¬ v 204 ∨ v 34 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b6 : ¬ v 6 := u9x1 (d10036 v h) b189 b49 (neg2 b204) b34 (neg2 b168) (neg2 b18) b235 b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  exact u4x4 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50) (neg2 b52)

theorem d10039 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 276 ∨ ¬ v 204 ∨ v 34 ∨ v 306 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ ¬ v 5 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b189 : v 189 := u12x0 (d10038 v h) b49 (neg2 b204) b34 (neg2 b127) b43 b230 b3 (neg2 b168) (neg2 b18) b235 b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b12 : v 12 := u5x0 h.g41.c5523 b122 b46 b194 (neg2 b248)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d10040 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b34 : ¬ v 34 := u13x0 (d10028 v h) b273 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b204 : v 204 := u13x0 (d10035 v h) b273 (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b49 : v 49 := u14x0 (d10039 v h) (neg2 b276) (neg2 b204) b34 b306 (neg2 b127) b43 b230 b3 (neg2 b5) (neg2 b168) (neg2 b18) b235 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g10.c1002 b7 b9 b78 b79 b80

theorem d10041 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 136 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  exact u4x4 (d9173 v h) (neg2 b136) (neg2 b265) (neg2 b17) (neg2 b1)

theorem d10042 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 10 ∨ v 34 ∨ ¬ v 163 ∨ ¬ v 136 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  exact u5x5 h.g40.c5224 b10 (neg2 b136) b45 b194 b230

theorem d10043 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b36 : v 36 := u12x0 (d10021 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b273 : v 273 := u12x0 (d10040 v h) (neg2 b127) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b49 : v 49 := u9x0 (d10042 v h) b10 b34 (neg2 b163) (neg2 b136) b230 b3 (neg2 b168) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d10044 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 34 ∨ v 273 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b248 : v 248 := u10x0 (d10013 v h) b49 b323 (neg2 b20) b36 b3 b7 (neg2 b168) (neg2 b18) b2
  have b204 : ¬ v 204 := u5x3 h.g38.c4920 b7 b36 (neg2 b168) b225
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  exact u17x17 (d10014 v h) (neg2 b248) b9 b11 (neg2 b6) (neg2 b27) b204 b273 (neg2 b34) b306 b362 b334 b36 b3 b240 b7 (neg2 b168) b2

theorem d10045 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 204 ∨ ¬ v 27 ∨ v 240 ∨ ¬ v 5 ∨ v 132 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  exact u5x5 h.g43.c6009 b31 b132 b47 b204 b240

theorem d10046 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 273 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b49 : v 49 := u15x0 (d10044 v h) (neg2 b34) b273 b306 (neg2 b20) (neg2 b163) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4796 b132 b43 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b204 : ¬ v 204 := u7x0 (d9308 v h) b25 b36 b28 b153 b7 (neg2 b168)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b248 : ¬ v 248 := u17x0 (d10014 v h) b9 b11 (neg2 b6) (neg2 b27) b204 b273 (neg2 b34) b306 b362 b334 b36 b3 b240 b7 (neg2 b168) b2
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b331 : ¬ v 331 := u3x0 h.g51.c7015 (neg2 b212) b11
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b13 : ¬ v 13 := u7x0 (d10045 v h) b204 (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b80 : v 80 := u4x0 (d7922 v h) b13 b7 b11
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  exact u5x5 h.g13.c1573 b25 b29 b66 b67 (neg2 b80)

theorem d10047 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 248 ∨ ¬ v 189 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 43 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b13 : ¬ v 13 := u7x0 (d10045 v h) b204 (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b80 : v 80 := u4x0 (d7922 v h) b13 b7 b11
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g54.c7354 (neg2 b372) (neg2 b248) b30

theorem d10048 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 273 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u14x0 (d10046 v h) b273 b306 (neg2 b20) (neg2 b163) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b204 : v 204 := u13x0 (d10047 v h) (neg2 b248) (neg2 b189) (neg2 b6) (neg2 b20) b43 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u5x5 h.g41.c5523 b12 b122 b46 b194 (neg2 b248)

theorem d10049 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 27 ∨ v 240 ∨ ¬ v 5 ∨ v 132 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b13 : ¬ v 13 := u7x0 (d10045 v h) b204 (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b15 : v 15 := u5x4 h.g9.c866 b2 b9 b11 b13
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6334 b32 b132 b48 b204 b240

theorem d10050 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b34 : ¬ v 34 := u14x0 (d10046 v h) b273 b306 (neg2 b20) (neg2 b163) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b49 : v 49 := u14x0 (d10048 v h) b273 b306 (neg2 b20) (neg2 b163) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4796 b132 b43 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b204 : v 204 := u6x0 (d10049 v h) (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u7x2 (d9308 v h) (neg2 b204) b25 b28 b153 b7 (neg2 b168)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u7x7 (d9065 v h) b80 b78 b44 b77 (neg2 b41) b7 (neg2 b1)

theorem d10051 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 10 ∨ ¬ v 136 ∨ v 127 ∨ v 230 ∨ v 3 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b34 : v 34 := u9x2 (d10042 v h) b49 b10 (neg2 b163) (neg2 b136) b230 b3 (neg2 b168) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b53 : v 53 := u5x3 h.g40.c5230 b10 (neg2 b136) b45 b230
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  exact u4x4 h.g5.c467 (neg2 b20) (neg2 b21) (neg2 b52) (neg2 b53)

theorem d10052 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : ¬ v 127 := u11x0 (d10043 v h) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b273 : v 273 := u13x0 (d10050 v h) b306 (neg2 b20) (neg2 b163) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b49 : v 49 := u11x0 (d10051 v h) b10 (neg2 b136) b127 b230 b3 b7 (neg2 b168) b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4796 b132 b43 b51 b240
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b204 : v 204 := u6x0 (d10049 v h) (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b36 : v 36 := u7x2 (d9308 v h) (neg2 b204) b25 b28 b153 b7 (neg2 b168)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d10053 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b43 : v 43 := u10x0 (d10052 v h) b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b36 : v 36 := u12x0 (d9973 v h) (neg2 b194) (neg2 b26) (neg2 b204) b25 b153 (neg2 b168) b7 (neg2 b17) b235 b199 (neg2 b158)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b27 : ¬ v 27 := u8x5 (d9990 v h) (neg2 b30) b225 (neg2 b26) b153 b189 (neg2 b5) (neg2 b34)
  have b22 : ¬ v 22 := u4x1 h.g4.c375 (neg2 b18) (neg2 b26) (neg2 b30)
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d10054 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b43 : v 43 := u10x0 (d10052 v h) b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b34 : ¬ v 34 := u10x0 (d10053 v h) b230 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4434 b2 b34 (neg2 b158) (neg2 b194)
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  exact u4x4 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58) (neg2 b60)

theorem d10055 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 127 ∨ v 43 ∨ v 240 ∨ ¬ v 5 ∨ v 132 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  exact u6x6 (d10049 v h) b204 (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)

theorem d10056 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 34 ∨ v 43 ∨ ¬ v 230 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 267 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u7x0 (d10055 v h) (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b225 : v 225 := u5x4 h.g38.c4920 b7 b36 (neg2 b168) (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4922 b7 b36 (neg2 b168) (neg2 b204)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b41 : v 41 := u5x2 h.g33.c4141 b3 b122 b194 (neg2 b225)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4816 (neg2 b127) (neg2 b163) b51 b59
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : v 29 := u5x0 h.g41.c5365 b132 b45 b53 b240
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d10057 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 43 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b230 : v 230 := u9x0 (d10054 v h) b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b127 : ¬ v 127 := u12x0 (d10056 v h) (neg2 b34) b43 (neg2 b230) b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) b267 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4789 b132 (neg2 b163) b51 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b204 : v 204 := u6x0 (d10049 v h) (neg2 b27) b240 (neg2 b5) b132 (neg2 b1)
  exact u7x7 (d9308 v h) (neg2 b204) b25 b36 b28 b153 b7 (neg2 b168)

theorem d10058 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 307 ∨ ¬ v 230 ∨ v 3 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10059 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : v 230 := u9x0 (d10054 v h) b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b34 : ¬ v 34 := u10x0 (d10057 v h) b43 b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b266 : ¬ v 266 := u7x0 (d10058 v h) b307 (neg2 b230) b3 (neg2 b168) (neg2 b18) (neg2 b262)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b204 : v 204 := u7x0 (d10055 v h) (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d10060 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 17 ∨ v 41 ∨ v 240 ∨ v 132 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b25 : v 25 := u4x1 (d8038 v h) b204 b41 b240
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d10061 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b230 : v 230 := u9x0 (d10054 v h) b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b43 : v 43 := u9x0 (d10059 v h) b3 b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b204 : v 204 := u7x0 (d10060 v h) (neg2 b17) b41 b240 b132 (neg2 b18) (neg2 b158)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  exact u5x5 h.g40.c5305 b21 (neg2 b136) b45 b199 b235

theorem d10062 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 10 ∨ v 273 ∨ v 4 ∨ ¬ v 127 ∨ v 6 ∨ v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u7x0 (d10055 v h) (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  exact u5x5 (d9995 v h) b4 (neg2 b194) b305 b308 b2

theorem d10063 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : v 3 := u8x0 (d10061 v h) b240 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u8x0 (d9982 v h) (neg2 b36) b163 (neg2 b3) (neg2 b8) (neg2 b17) b235 b199
  have b43 : v 43 := u10x0 (d10062 v h) b10 b273 b4 (neg2 b127) b6 b240 (neg2 b5) b7 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b204 : v 204 := u7x0 (d10060 v h) (neg2 b17) b41 b240 b132 (neg2 b18) (neg2 b158)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d10064 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 308 ∨ v 3 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d10065 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 6 ∨ v 194 ∨ v 230 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d10066 (v : Nat → Prop) (h : Inputs v) : v 308 ∨ v 307 ∨ v 3 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : ¬ v 308 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b36 : v 36 := u11x0 (d10064 v h) b308 b3 (neg2 b240) b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  exact u7x7 (d10037 v h) (neg2 b306) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)

theorem d10067 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 343 ∨ v 371 ∨ v 315 ∨ v 28 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b25 : v 25 := u10x9 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168)
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d10068 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 204 ∨ v 230 ∨ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b28 : ¬ v 28 := u11x0 (d9956 v h) (neg2 b6) b43 (neg2 b26) (neg2 b168) b204 (neg2 b240) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b308 : v 308 := u10x0 (d10066 v h) b307 b3 (neg2 b240) b7 (neg2 b168) (neg2 b18) b235 b199 (neg2 b262)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  have b36 : v 36 := u10x0 (d10067 v h) b343 b371 b315 b28 (neg2 b34) (neg2 b26) (neg2 b240) b7 (neg2 b168)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b45 : v 45 := u5x2 h.g40.c5200 b10 b122 (neg2 b208) b230
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b33 : ¬ v 33 := u4x0 h.g7.c620 (neg2 b37) (neg2 b41) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  exact u8x8 (d9229 v h) b78 b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)

theorem d10069 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 127 ∨ v 204 ∨ v 230 ∨ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u13x0 (d10068 v h) (neg2 b34) (neg2 b127) b204 b230 b43 b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d10070 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 3 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b225 : v 225 := u9x0 (d10020 v h) b34 (neg2 b20) b36 b153 b7 (neg2 b168) (neg2 b18) b2
  have b308 : v 308 := u11x1 (d10064 v h) b36 b3 (neg2 b240) b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d10071 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 113 ∨ v 44 ∨ ¬ v 50 ∨ v 315 ∨ v 313 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 114 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b49 : v 49 := u4x3 (d9115 v h) b52 (neg2 b168) (neg2 b240)
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b25 : ¬ v 25 := u4x0 h.g6.c561 (neg2 b26) (neg2 b49) (neg2 b50)
  exact u8x8 (d9229 v h) b78 b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)

theorem d10072 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 34 ∨ ¬ v 127 ∨ ¬ v 26 ∨ v 230 ∨ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b36 : v 36 := u10x0 (d10070 v h) b34 b3 (neg2 b240) b7 (neg2 b168) (neg2 b18) b235 b199 b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b308 : v 308 := u10x0 (d10066 v h) b307 b3 (neg2 b240) b7 (neg2 b168) (neg2 b18) b235 b199 (neg2 b262)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b50 : v 50 := u5x3 h.g34.c4426 b2 b34 b153 b225
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b45 : v 45 := u5x2 h.g40.c5200 b10 b122 (neg2 b208) b230
  have b33 : ¬ v 33 := u4x0 h.g7.c620 (neg2 b37) (neg2 b41) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b20 : ¬ v 20 := u14x0 (d10071 v h) b113 b44 (neg2 b50) b315 b313 (neg2 b41) (neg2 b26) b114 (neg2 b240) b7 (neg2 b168) (neg2 b18) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b28 : v 28 := u10x0 (d9089 v h) (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  exact u4x4 h.g6.c569 (neg2 b26) (neg2 b28) (neg2 b50) (neg2 b52)

theorem d10073 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 204 ∨ v 230 ∨ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b34 : ¬ v 34 := u12x0 (d10069 v h) (neg2 b127) b204 b230 b43 b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u13x0 (d10072 v h) b34 (neg2 b127) (neg2 b26) b230 b43 b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b49 : v 49 := u9x0 (d10042 v h) b10 b34 (neg2 b163) (neg2 b136) b230 b3 (neg2 b168) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b323 : ¬ v 323 := u3x0 h.g50.c6946 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b17 : ¬ v 17 := u4x0 h.g5.c451 (neg2 b20) (neg2 b49) (neg2 b52)
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d10074 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 25 ∨ v 28 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d10075 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 230 ∨ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b127 : ¬ v 127 := u11x0 (d10073 v h) b204 b230 b43 b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5026 b127 (neg2 b168) b199 (neg2 b240)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b189 : ¬ v 189 := u6x0 (d10074 v h) b25 b28 (neg2 b240) b7 (neg2 b168)
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b41 : v 41 := u5x2 h.g34.c4303 b25 b132 b204 (neg2 b225)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b11 : ¬ v 11 := u7x0 (d9998 v h) (neg2 b6) (neg2 b41) b230 (neg2 b49) (neg2 b5) (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d10076 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u10x0 (d10075 v h) b230 b43 b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4921 b7 (neg2 b168) (neg2 b204) (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b49 : v 49 := u9x0 (d10042 v h) b10 b34 (neg2 b163) (neg2 b136) b230 b3 (neg2 b168) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d10077 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 230 ∨ v 3 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b308 : v 308 := u11x1 (d10064 v h) b36 b3 (neg2 b240) b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10078 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 230 ∨ v 43 ∨ v 3 ∨ v 276 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b127 : v 127 := u5x1 h.g39.c5025 b20 (neg2 b168) b199 b235
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b11 : v 11 := u6x1 (d10002 v h) (neg2 b230) b305 b4 b273 b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b6 : v 6 := u5x0 h.g10.c1120 b73 (neg2 b70) b75 b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b225 : v 225 := u5x4 h.g39.c5152 b9 b37 b153 b189
  exact u5x5 h.g33.c4141 b3 b122 b41 b194 (neg2 b225)

theorem d10079 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b230 : v 230 := u9x0 (d10076 v h) b43 b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b36 : v 36 := u11x0 (d10077 v h) (neg2 b230) b3 (neg2 b240) b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  have b34 : ¬ v 34 := u12x0 (d10078 v h) (neg2 b36) (neg2 b230) b43 b3 b276 (neg2 b240) (neg2 b5) (neg2 b168) b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b266 : ¬ v 266 := u7x0 (d10058 v h) b307 (neg2 b230) b3 (neg2 b168) (neg2 b18) (neg2 b262)
  have b308 : v 308 := u10x0 (d10066 v h) b307 b3 (neg2 b240) b7 (neg2 b168) (neg2 b18) b235 b199 (neg2 b262)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b52 : ¬ v 52 := u4x3 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  exact u4x4 (d9115 v h) b52 (neg2 b168) (neg2 b240) b49

theorem d10080 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  exact u5x5 h.g40.c5305 b21 (neg2 b136) b45 b199 b235

theorem d10081 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 230 ∨ ¬ v 43 ∨ v 3 ∨ ¬ v 5 ∨ v 132 ∨ ¬ v 8 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b136 : ¬ v 136 := u6x0 (d10080 v h) (neg2 b43) (neg2 b5) b235 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b11 : v 11 := u6x1 (d10002 v h) (neg2 b230) b305 b4 b273 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b30 : v 30 := u5x0 h.g42.c5689 b132 b46 (neg2 b212) b62
  have b38 : v 38 := u5x1 h.g42.c5657 b22 b46 b199 b235
  exact u4x4 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34) (neg2 b38)

theorem d10082 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b43 : v 43 := u8x0 (d10079 v h) b3 (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b136 : ¬ v 136 := u6x0 (d10080 v h) (neg2 b43) (neg2 b5) b235 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b36 : v 36 := u11x0 (d10077 v h) (neg2 b230) b3 (neg2 b240) b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b34 : ¬ v 34 := u13x0 (d10081 v h) (neg2 b36) (neg2 b26) (neg2 b57) (neg2 b230) (neg2 b43) b3 (neg2 b5) b132 (neg2 b8) b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b28 : v 28 := u6x2 (d10074 v h) (neg2 b189) b25 (neg2 b240) b7 (neg2 b168)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g6.c569 (neg2 b26) (neg2 b28) (neg2 b50)
  exact u4x4 (d9115 v h) b52 (neg2 b168) (neg2 b240) b49

theorem d10083 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b240 : v 240 := u7x0 (d10063 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b3 : v 3 := u7x0 (d10082 v h) (neg2 b5) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u8x0 (d9982 v h) (neg2 b36) b163 (neg2 b3) (neg2 b8) (neg2 b17) b235 b199
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b11 : v 11 := u10x4 (d9934 v h) b12 b335 b363 (neg2 b248) b362 b334 b361 b333 b2
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  exact u7x7 (d9904 v h) (neg2 b11) (neg2 b248) b194 (neg2 b43) (neg2 b3) (neg2 b5) (neg2 b1)

theorem d10084 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 240 ∨ v 132 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d10085 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 34 ∨ v 36 ∨ v 43 ∨ v 153 ∨ v 240 ∨ ¬ v 6 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b35 : v 35 := u5x1 h.g36.c4684 b5 b43 b189 b59
  have b204 : v 204 := u7x0 (d10084 v h) (neg2 b35) (neg2 b34) b43 b240 b132 (neg2 b158)
  have b33 : v 33 := u6x1 (d9120 v h) b36 b189 (neg2 b204) (neg2 b168) b7
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4796 b132 b43 b51 b240
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d10086 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 36 ∨ v 43 ∨ v 3 ∨ v 240 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b189 : v 189 := u13x0 (d10085 v h) (neg2 b34) b36 b43 b153 b240 (neg2 b6) (neg2 b163) b5 b7 (neg2 b8) (neg2 b168) (neg2 b158)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b204 : ¬ v 204 := u5x3 h.g38.c4920 b7 b36 (neg2 b168) b225
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b35 : ¬ v 35 := u7x1 (d10084 v h) b204 (neg2 b34) b43 b240 b132 (neg2 b158)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  exact u5x5 h.g36.c4679 b5 b35 (neg2 b163) b51 b225

theorem d10087 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 43 ∨ v 3 ∨ v 240 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b34 : ¬ v 34 := u11x0 (d10086 v h) b36 b43 b3 b240 b306 (neg2 b163) b5 b7 (neg2 b168) b2
  have b225 : v 225 := u9x0 (d10020 v h) b34 (neg2 b20) b36 b153 b7 (neg2 b168) (neg2 b18) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d10088 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 59 ∨ ¬ v 58 ∨ v 43 ∨ v 240 ∨ v 132 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d10089 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 35 ∨ v 34 ∨ v 43 ∨ v 153 ∨ v 240 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 5 ∨ v 132 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b204 : v 204 := u7x0 (d10088 v h) (neg2 b59) (neg2 b58) b43 b240 b132 (neg2 b158)
  have b57 : v 57 := u4x1 (d9126 v h) b60 (neg2 b204) (neg2 b168)
  have b50 : ¬ v 50 := u4x1 h.g9.c757 (neg2 b49) (neg2 b57) (neg2 b58)
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b27 : v 27 := u5x0 h.g37.c4796 b132 b43 b51 b240
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d10090 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 51 ∨ ¬ v 50 ∨ v 43 ∨ v 240 ∨ v 132 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4790 b132 b43 b204 b240
  exact u4x4 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d10093 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 50 ∨ v 240 ∨ v 127 ∨ v 132 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b54 : v 54 := u5x3 h.g42.c5690 b30 b132 b46 b240
  exact u4x4 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b50) (neg2 b54)

theorem d10094 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 51 ∨ ¬ v 248 ∨ v 363 ∨ v 335 ∨ ¬ v 36 ∨ v 3 ∨ v 362 ∨ v 334 ∨ ¬ v 6 ∨ ¬ v 8 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b54 : ¬ v 54 := u4x3 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b51)
  exact u5x5 h.g41.c5484 b11 b38 b153 b54 (neg2 b248)

theorem d10095 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 3 ∨ v 240 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d10083 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b36 : v 36 := u12x0 (d10087 v h) b43 b3 b240 b306 (neg2 b20) (neg2 b163) b5 b7 (neg2 b168) (neg2 b18) b2
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b189 : v 189 := u13x0 (d10089 v h) b35 b34 b43 b153 b240 (neg2 b20) (neg2 b163) b5 b132 (neg2 b168) (neg2 b18) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b11 : v 11 := u12x0 (d10094 v h) (neg2 b51) (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b230 : ¬ v 230 := u7x2 (d10058 v h) (neg2 b266) b307 b3 (neg2 b168) (neg2 b18) (neg2 b262)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d10096 (v : Nat → Prop) (h : Inputs v) : v 308 ∨ v 36 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 3 ∨ v 240 ∨ v 306 ∨ v 4 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : ¬ v 308 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b204 : ¬ v 204 := u6x3 (d9120 v h) b36 b33 b189 (neg2 b168) b7
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d10097 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 43 ∨ v 3 ∨ v 240 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b308 : v 308 := u13x0 (d10096 v h) b36 (neg2 b34) (neg2 b43) b3 b240 b306 b4 (neg2 b163) b5 b7 (neg2 b168) b2
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b204 : ¬ v 204 := u5x3 h.g38.c4920 b7 b36 (neg2 b168) b225
  have b189 : v 189 := u5x3 h.g38.c4908 b7 b36 b153 b225
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4781 b132 (neg2 b163) b204 b240
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b59 : ¬ v 59 := u4x3 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57)
  exact u5x5 h.g36.c4681 b5 b35 (neg2 b163) b51 b59

theorem d10098 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 3 ∨ v 306 ∨ ¬ v 20 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : v 225 := u9x0 (d10020 v h) b34 (neg2 b20) b36 b153 b7 (neg2 b168) (neg2 b18) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d10099 (v : Nat → Prop) (h : Inputs v) : v 308 ∨ v 35 ∨ v 34 ∨ ¬ v 43 ∨ v 3 ∨ v 240 ∨ v 306 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 5 ∨ v 132 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : ¬ v 308 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b59)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b204 : ¬ v 204 := u4x2 (d9126 v h) b60 b57 (neg2 b168)
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d10100 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 240 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d10083 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b43 : v 43 := u8x0 (d10095 v h) b3 b240 b7 (neg2 b168) b235 b199 (neg2 b1)
  have b34 : ¬ v 34 := u12x0 (d10097 v h) (neg2 b43) b3 b240 b306 (neg2 b20) (neg2 b163) b5 b7 (neg2 b168) (neg2 b18) b2
  have b36 : v 36 := u9x0 (d10098 v h) b34 b3 b306 (neg2 b20) b7 (neg2 b168) (neg2 b18) b2
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b308 : v 308 := u14x0 (d10099 v h) b35 b34 (neg2 b43) b3 b240 b306 (neg2 b20) (neg2 b163) b5 b132 (neg2 b168) (neg2 b18) b2
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b11 : v 11 := u12x0 (d10094 v h) (neg2 b51) (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d10101 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 43 ∨ v 153 ∨ ¬ v 3 ∨ v 240 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b189 : v 189 := u13x0 (d10085 v h) (neg2 b34) b36 b43 b153 b240 (neg2 b6) (neg2 b163) b5 b7 (neg2 b8) (neg2 b168) (neg2 b158)
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b204 : ¬ v 204 := u5x3 h.g38.c4922 b7 b36 (neg2 b168) b60
  have b52 : v 52 := u5x3 h.g38.c4916 b7 b36 b153 b60
  have b35 : ¬ v 35 := u7x1 (d10084 v h) b204 (neg2 b34) b43 b240 b132 (neg2 b158)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  exact u5x5 h.g36.c4681 b5 b35 (neg2 b163) b51 b59

theorem d10102 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 34 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 163 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b57 : ¬ v 57 := u4x2 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b60)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u6x6 (d9847 v h) b57 (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)

theorem d10103 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 153 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u8x0 (d10102 v h) b34 (neg2 b3) (neg2 b20) (neg2 b163) (neg2 b168) (neg2 b18) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b225 : v 225 := u9x0 (d10020 v h) b34 (neg2 b20) b36 b153 b7 (neg2 b168) (neg2 b18) b2
  have b52 : v 52 := u5x3 h.g38.c4916 b7 b36 b153 b60
  have b49 : v 49 := u6x5 (d9872 v h) (neg2 b225) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d10104 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 212 ∨ v 230 ∨ v 194 ∨ ¬ v 189 ∨ ¬ v 41 ∨ ¬ v 3 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d10105 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 163 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  exact u4x4 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50) (neg2 b51)

theorem d10106 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 189 ∨ v 33 ∨ v 345 ∨ v 317 ∨ v 373 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b347 : ¬ v 347 := u3x0 h.g52.c7143 (neg2 b230) b34
  have b375 : ¬ v 375 := u3x0 h.g55.c7375 (neg2 b230) b34
  have b319 : ¬ v 319 := u3x0 h.g50.c6911 (neg2 b230) b34
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d10107 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d10083 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : v 3 := u7x0 (d10100 v h) b240 b7 (neg2 b168) b235 b199 (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b20)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b34 : ¬ v 34 := u14x0 (d10101 v h) b43 b153 (neg2 b3) b240 (neg2 b6) (neg2 b20) (neg2 b163) b5 b7 (neg2 b8) (neg2 b168) (neg2 b18) (neg2 b158)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b36 : v 36 := u10x0 (d10103 v h) b34 b153 (neg2 b3) (neg2 b20) (neg2 b163) b7 (neg2 b168) (neg2 b18) b2
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b189 : v 189 := u13x0 (d10089 v h) b35 b34 b43 b153 b240 (neg2 b20) (neg2 b163) b5 b132 (neg2 b168) (neg2 b18) b2
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b51 : v 51 := u5x3 h.g36.c4690 b5 b35 b43 b59
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b204 : v 204 := u7x0 (d10090 v h) (neg2 b51) (neg2 b50) b43 b240 b132 (neg2 b158)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b270 : ¬ v 270 := u5x0 (d10105 v h) (neg2 b50) (neg2 b51) (neg2 b163) (neg2 b158)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b11 : ¬ v 11 := u10x0 (d10093 v h) (neg2 b25) (neg2 b41) (neg2 b50) b240 b127 b132 b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b212 : ¬ v 212 := u8x1 (d10104 v h) (neg2 b271) b230 b194 (neg2 b189) (neg2 b41) (neg2 b3) b122
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d10108 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 3 ∨ ¬ v 240 ∨ ¬ v 6 ∨ v 5 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b52 : v 52 := u5x3 h.g38.c4924 b7 b36 (neg2 b168) (neg2 b240)
  have b204 : ¬ v 204 := u5x3 h.g38.c4921 b7 b36 (neg2 b168) (neg2 b240)
  have b308 : v 308 := u11x1 (d10064 v h) b36 b3 (neg2 b240) b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b35 : v 35 := u5x1 h.g36.c4679 b5 (neg2 b163) b51 b225
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d10109 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 59 ∨ ¬ v 58 ∨ ¬ v 163 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d10110 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 35 ∨ v 34 ∨ v 3 ∨ v 276 ∨ ¬ v 20 ∨ v 5 ∨ v 7 ∨ ¬ v 8 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b270 : ¬ v 270 := u5x0 (d10109 v h) (neg2 b59) (neg2 b58) (neg2 b163) (neg2 b158)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b21 : v 21 := u5x0 h.g40.c5305 (neg2 b136) b45 b199 b235
  have b10 : v 10 := u5x0 h.g40.c5224 (neg2 b136) b45 b194 b230
  exact u4x4 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d10111 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b240 : v 240 := u6x0 (d10107 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d10083 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b34 : ¬ v 34 := u12x0 (d10108 v h) b3 (neg2 b240) (neg2 b6) b5 b7 (neg2 b8) (neg2 b168) (neg2 b18) b235 b199 (neg2 b158)
  have b36 : v 36 := u10x0 (d10070 v h) b34 b3 (neg2 b240) b7 (neg2 b168) (neg2 b18) b235 b199 b2
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b189 : v 189 := u12x0 (d10110 v h) b35 b34 b3 b276 (neg2 b20) b5 b7 (neg2 b8) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b230 : ¬ v 230 := u7x2 (d10058 v h) (neg2 b266) b307 b3 (neg2 b168) (neg2 b18) (neg2 b262)
  have b308 : v 308 := u10x0 (d10066 v h) b307 b3 (neg2 b240) b7 (neg2 b168) (neg2 b18) b235 b199 (neg2 b262)
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b49 : v 49 := u7x5 (d9452 v h) (neg2 b168) (neg2 b240) (neg2 b50) b199 (neg2 b18) b127
  have b270 : ¬ v 270 := u5x0 (d10105 v h) (neg2 b50) (neg2 b51) (neg2 b163) (neg2 b158)
  have b11 : v 11 := u12x0 (d10094 v h) (neg2 b51) (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b30 : v 30 := u5x0 h.g42.c5691 b132 b46 b54 (neg2 b248)
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25) (neg2 b30)

theorem d10112 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 3 ∨ ¬ v 240 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 5 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b52 : v 52 := u5x3 h.g38.c4924 b7 b36 (neg2 b168) (neg2 b240)
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b49 : ¬ v 49 := u4x2 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u5x5 h.g36.c4679 b5 b35 (neg2 b163) b51 b225

theorem d10113 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 60 ∨ v 35 ∨ v 34 ∨ v 153 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ v 269 ∨ ¬ v 168 ∨ v 272 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b270 : ¬ v 270 := u5x0 (d10109 v h) (neg2 b59) (neg2 b58) (neg2 b163) (neg2 b158)
  have b204 : ¬ v 204 := u4x2 (d9126 v h) b60 b57 (neg2 b168)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d10114 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b5 : ¬ v 5 := u6x0 (d10083 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b240 : v 240 := u6x0 (d10107 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b3 : v 3 := u6x0 (d10111 v h) b7 (neg2 b168) b235 b199 (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b20)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b36 : v 36 := u10x0 (d10112 v h) (neg2 b3) (neg2 b240) (neg2 b20) (neg2 b163) b5 b7 (neg2 b168) (neg2 b18) b2
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b60 : ¬ v 60 := u8x0 (d10102 v h) b34 (neg2 b3) (neg2 b20) (neg2 b163) (neg2 b168) (neg2 b18) b2
  have b189 : v 189 := u12x0 (d10113 v h) b60 b35 b34 b153 (neg2 b3) (neg2 b163) b5 b269 (neg2 b168) b272 b2
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b51 : v 51 := u5x3 h.g36.c4690 b5 b35 b43 b59
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  exact u7x7 (d9452 v h) (neg2 b168) (neg2 b240) (neg2 b50) b199 (neg2 b18) b49 b127

theorem d10115 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 204 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d10116 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 4 ∨ v 240 ∨ v 273 ∨ ¬ v 36 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 127 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b204 : v 204 := u7x0 (d10055 v h) (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b59 : ¬ v 59 := u6x0 (d10115 v h) (neg2 b204) (neg2 b5) (neg2 b7) (neg2 b168) (neg2 b1)
  have b194 : v 194 := u5x3 h.g37.c4738 b6 (neg2 b127) b43 b59
  have b51 : v 51 := u5x3 h.g37.c4717 b6 b122 b43 b59
  have b11 : v 11 := u6x1 (d10001 v h) (neg2 b194) b305 b4 b273 b2
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  exact u5x5 h.g42.c5646 b22 b38 b163 b54 (neg2 b248)

theorem d10117 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 41 ∨ v 4 ∨ v 33 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : v 194 := u5x3 h.g33.c4195 b3 b33 b41 (neg2 b225)
  exact u5x5 (d9995 v h) b4 (neg2 b194) b305 b308 b2

theorem d10118 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 41 ∨ v 4 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 163 ∨ v 3 ∨ ¬ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u5x4 h.g33.c4196 b3 b33 b41 b194
  have b11 : v 11 := u6x1 (d10002 v h) (neg2 b230) b305 b4 b273 b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u5x5 h.g42.c5641 b22 b38 b163 b199 b62

theorem d10119 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 36 ∨ v 163 ∨ ¬ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d10120 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 240 ∨ v 11 ∨ v 273 ∨ ¬ v 36 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 127 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b43 : v 43 := u12x0 (d10116 v h) b4 b240 b273 (neg2 b36) b132 (neg2 b17) (neg2 b127) (neg2 b5) (neg2 b7) (neg2 b168) (neg2 b1)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  exact u4x4 (d7984 v h) b230 b3 b41 b194

theorem d10121 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 34 ∨ v 240 ∨ v 306 ∨ v 273 ∨ v 132 ∨ ¬ v 127 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u7x0 (d10055 v h) (neg2 b127) b43 b240 (neg2 b5) b132 (neg2 b1)
  have b59 : ¬ v 59 := u6x0 (d10115 v h) (neg2 b204) (neg2 b5) (neg2 b7) (neg2 b168) (neg2 b1)
  have b194 : v 194 := u5x3 h.g37.c4738 b6 (neg2 b127) b43 b59
  have b51 : v 51 := u5x3 h.g37.c4717 b6 b122 b43 b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b230 : ¬ v 230 := u5x4 h.g34.c4424 b2 b34 b153 (neg2 b194)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  exact u14x14 (d10039 v h) b49 (neg2 b276) (neg2 b204) b34 b306 (neg2 b127) b43 b230 b3 (neg2 b5) (neg2 b168) (neg2 b18) b235 (neg2 b1)

theorem d10122 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 204 ∨ ¬ v 4 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d10123 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 11 ∨ v 306 ∨ v 273 ∨ ¬ v 36 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 127 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : v 4 := u12x0 (d10120 v h) b240 b11 b273 (neg2 b36) b132 (neg2 b17) (neg2 b127) (neg2 b5) (neg2 b7) (neg2 b168) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b36)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b43 : v 43 := u13x0 (d10121 v h) b34 b240 b306 b273 b132 (neg2 b127) (neg2 b5) (neg2 b7) (neg2 b168) (neg2 b18) b235 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b204 : v 204 := u7x0 (d10060 v h) (neg2 b17) b41 b240 b132 (neg2 b18) (neg2 b158)
  have b58 : ¬ v 58 := u7x0 (d10122 v h) (neg2 b204) (neg2 b4) (neg2 b17) (neg2 b8) (neg2 b168) (neg2 b18)
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10124 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 11 ∨ ¬ v 36 ∨ ¬ v 17 ∨ ¬ v 127 ∨ v 163 ∨ v 6 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b41 : v 41 := u10x1 (d10118 v h) b194 b4 (neg2 b36) (neg2 b17) b163 b3 (neg2 b7) b199 (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d10125 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 43 ∨ v 34 ∨ v 33 ∨ ¬ v 127 ∨ v 6 ∨ v 153 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d10126 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 34 ∨ v 33 ∨ ¬ v 127 ∨ v 6 ∨ v 153 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b189 : v 189 := u8x0 (d10125 v h) b43 b34 b33 (neg2 b127) b6 b153 b2
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b225 : ¬ v 225 := u8x4 (d8378 v h) b33 b374 b346 b318 b373 b345 b317
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  exact u5x5 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194) b225

theorem d10127 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b7 : v 7 := u5x0 (d10114 v h) (neg2 b168) b235 b199 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b11 : ¬ v 11 := u7x0 (d10119 v h) (neg2 b36) b163 (neg2 b7) b235 b199 (neg2 b1)
  have b240 : v 240 := u14x0 (d10123 v h) b11 b306 b273 (neg2 b36) b132 (neg2 b17) (neg2 b127) (neg2 b5) (neg2 b7) (neg2 b168) (neg2 b18) b235 (neg2 b1)
  have b4 : v 4 := u12x0 (d10124 v h) b11 (neg2 b36) (neg2 b17) (neg2 b127) b163 b6 (neg2 b5) b3 (neg2 b7) b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b36)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b43 : v 43 := u7x0 (d10126 v h) b34 b33 (neg2 b127) b6 b153 b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b225 : ¬ v 225 := u4x2 (d8039 v h) b204 b25 b41
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10129 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 212 ∨ v 336 ∨ v 364 ∨ v 11 ∨ v 362 ∨ v 334 ∨ v 361 ∨ v 333 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d10130 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 11 ∨ v 366 ∨ v 338 ∨ v 362 ∨ v 334 ∨ v 306 ∨ v 17 ∨ ¬ v 20 ∨ v 5 ∨ v 3 ∨ ¬ v 8 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d10131 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 189 ∨ ¬ v 34 ∨ v 17 ∨ ¬ v 20 ∨ v 5 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b225 : ¬ v 225 := u13x0 (d10130 v h) b11 b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b33 : ¬ v 33 := u4x0 h.g7.c621 (neg2 b38) (neg2 b41) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g7.c627 (neg2 b34) (neg2 b38) (neg2 b46)
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b76 : v 76 := u4x0 (d7892 v h) (neg2 b67) b11 b5
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  exact u3x3 h.g26.c3518 (neg2 b162) (neg2 b76) b19

theorem d10132 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d10114 v h) (neg2 b168) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10127 v h) (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10133 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 11 ∨ v 366 ∨ v 338 ∨ v 362 ∨ v 334 ∨ v 306 ∨ v 17 ∨ ¬ v 20 ∨ v 5 ∨ v 3 ∨ ¬ v 8 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b340 : ¬ v 340 := u3x0 h.g51.c7089 (neg2 b248) b22
  have b368 : ¬ v 368 := u3x0 h.g54.c7321 (neg2 b248) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d10134 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b7 : v 7 := u5x0 (d10114 v h) (neg2 b168) b235 b199 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b5 : ¬ v 5 := u5x0 (d10127 v h) (neg2 b168) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b11 : ¬ v 11 := u5x0 (d10132 v h) (neg2 b168) b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u13x0 (d10130 v h) b11 b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b189 : ¬ v 189 := u13x0 (d10133 v h) b11 b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  exact u12x12 (d10131 v h) b11 b189 (neg2 b34) b17 (neg2 b20) b5 b3 (neg2 b8) (neg2 b18) b235 b199 b2

theorem d10135 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 230 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b41 : v 41 := u6x1 (d10117 v h) (neg2 b225) b4 b33 b3 b2
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b62 : ¬ v 62 := u4x3 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b60)
  have b384 : ¬ v 384 := u3x0 h.g56.c7454 (neg2 b212) b62
  have b300 : ¬ v 300 := u3x0 h.g48.c6757 (neg2 b212) b62
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d10136 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u7x7 (d9941 v h) (neg2 b189) (neg2 b8) b57 b308 (neg2 b60) b3 (neg2 b158)

theorem d10137 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 34 ∨ v 240 ∨ ¬ v 276 ∨ v 163 ∨ v 4 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b27 : ¬ v 27 := u10x4 (d9986 v h) b4 (neg2 b6) (neg2 b225) b3 b168 b240 b132 (neg2 b5) b2
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b54 : ¬ v 54 := u4x3 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b51)
  exact u5x5 h.g42.c5645 b22 b38 b163 b54 b235

theorem d10138 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 34 ∨ v 240 ∨ ¬ v 276 ∨ ¬ v 17 ∨ v 163 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b11 : v 11 := u16x0 (d10137 v h) (neg2 b6) (neg2 b36) b34 b240 (neg2 b276) b163 b4 (neg2 b20) b3 (neg2 b8) b132 (neg2 b5) b168 b235 b2
  have b49 : ¬ v 49 := u7x3 (d9993 v h) (neg2 b11) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b25 : v 25 := u5x0 h.g34.c4344 b33 b168 b49 b240
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b194 : v 194 := u7x3 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b230 (neg2 b5) (neg2 b1)
  exact u5x5 h.g36.c4594 b26 b34 (neg2 b158) (neg2 b194) b240

theorem d10139 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 20 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b34 : ¬ v 34 := u12x0 (d10135 v h) b230 (neg2 b17) (neg2 b20) (neg2 b127) b3 (neg2 b8) (neg2 b204) b7 (neg2 b5) (neg2 b18) (neg2 b1)
  have b36 : v 36 := u10x0 (d10136 v h) b34 (neg2 b17) (neg2 b20) b3 (neg2 b8) (neg2 b204) b7 (neg2 b18) b2
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b6 : ¬ v 6 := u16x0 (d10138 v h) (neg2 b36) b34 b240 (neg2 b276) (neg2 b17) b163 (neg2 b20) b3 (neg2 b8) b132 (neg2 b5) b168 (neg2 b18) b235 (neg2 b1)
  have b43 : v 43 := u7x0 (d10126 v h) b34 b33 (neg2 b127) b6 b153 b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b225 : ¬ v 225 := u6x0 (d10117 v h) b41 b4 b33 b3 b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  exact u5x5 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194) b225

theorem d10140 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 163 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b27 : ¬ v 27 := u10x4 (d9986 v h) b4 (neg2 b6) (neg2 b225) b3 b168 b240 b132 (neg2 b5) b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b35 : ¬ v 35 := u4x1 h.g7.c652 (neg2 b34) (neg2 b50) (neg2 b51)
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b38 : v 38 := u5x1 h.g42.c5657 b22 b46 b199 b235
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d10141 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 11 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 34 ∨ ¬ v 163 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b176 : ¬ v 176 := u5x2 h.g42.c5648 b22 b38 b199 b235
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d10142 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 36 ∨ ¬ v 17 ∨ v 34 ∨ ¬ v 163 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 271 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b225 : ¬ v 225 := u14x0 (d10141 v h) b11 (neg2 b36) (neg2 b17) b34 (neg2 b163) (neg2 b20) b3 (neg2 b8) (neg2 b204) (neg2 b18) b235 b199 b2
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b51 : v 51 := u9x6 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b35 b27
  exact u12x12 (d10094 v h) b11 (neg2 b51) (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2

theorem d10143 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 11 ∨ v 33 ∨ v 34 ∨ ¬ v 6 ∨ v 4 ∨ v 3 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b41 : v 41 := u6x1 (d10117 v h) (neg2 b225) b4 b33 b3 b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  exact u5x5 h.g35.c4430 b2 b34 (neg2 b158) b189 (neg2 b230)

theorem d10144 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 163 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u10x0 (d10140 v h) (neg2 b163) (neg2 b20) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b36 : v 36 := u10x0 (d10136 v h) b34 (neg2 b17) (neg2 b20) b3 (neg2 b8) (neg2 b204) b7 (neg2 b18) b2
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b11 : v 11 := u13x0 (d10142 v h) (neg2 b36) (neg2 b17) b34 (neg2 b163) (neg2 b20) b3 (neg2 b8) (neg2 b271) (neg2 b5) b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u9x0 (d10143 v h) (neg2 b11) b33 b34 (neg2 b6) b4 b3 (neg2 b5) (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

theorem d10145 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 306 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u3x3 h.g48.c6811 (neg2 b307) (neg2 b189) b3

theorem d10146 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 36 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 163 ∨ ¬ v 20 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b176 : ¬ v 176 := u5x2 h.g42.c5648 b22 b38 b199 b235
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d10147 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b163 : v 163 := u10x0 (d10139 v h) (neg2 b20) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b34 : ¬ v 34 := u10x0 (d10140 v h) (neg2 b163) (neg2 b20) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b17 : ¬ v 17 := u10x0 (d10144 v h) (neg2 b163) (neg2 b20) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b36 : v 36 := u9x0 (d10145 v h) b34 b306 (neg2 b20) b3 (neg2 b204) b7 (neg2 b18) b2
  have b225 : ¬ v 225 := u14x0 (d10146 v h) (neg2 b36) (neg2 b41) b34 (neg2 b163) (neg2 b20) (neg2 b127) b3 (neg2 b8) (neg2 b204) (neg2 b5) b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b51 : ¬ v 51 := u12x1 (d10094 v h) b11 (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b240 : v 240 := u5x4 h.g37.c4796 b27 b132 b43 b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d10148 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 34 ∨ v 240 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 36 ∨ v 163 ∨ v 3 ∨ ¬ v 8 ∨ v 132 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g35.c4531 b26 b132 b168 b240
  have b37 : ¬ v 37 := u13x0 (d9891 v h) (neg2 b8) (neg2 b36) b194 (neg2 b25) b168 (neg2 b41) (neg2 b244) (neg2 b50) b240 b132 (neg2 b34) b122
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b53 : v 53 := u5x3 h.g40.c5159 b9 b37 b153 (neg2 b244)
  exact u4x4 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d10149 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 163 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b49 : v 49 := u14x0 (d10148 v h) (neg2 b34) b240 b230 (neg2 b244) (neg2 b36) b163 b3 (neg2 b8) b132 (neg2 b5) b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b11 : ¬ v 11 := u7x0 (d9993 v h) b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b1)
  have b6 : ¬ v 6 := u12x0 (d9994 v h) (neg2 b36) b3 (neg2 b276) (neg2 b271) b168 b240 (neg2 b49) b7 (neg2 b5) (neg2 b34) (neg2 b1)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b43 : v 43 := u5x2 h.g37.c4715 b6 b122 b51 b230
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d10150 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 58 ∨ v 189 ∨ v 11 ∨ v 163 ∨ v 153 ∨ ¬ v 18 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  exact u4x4 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b58) (neg2 b62)

theorem d10151 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 12 ∨ v 336 ∨ v 364 ∨ ¬ v 212 ∨ v 11 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  exact u10x10 (d10129 v h) b12 (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2

theorem d10152 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 78 ∨ v 44 ∨ ¬ v 46 ∨ ¬ v 38 ∨ ¬ v 30 ∨ v 114 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u4x0 h.g6.c537 (neg2 b30) (neg2 b41) (neg2 b46)
  have b33 : ¬ v 33 := u4x0 h.g7.c621 (neg2 b38) (neg2 b41) (neg2 b46)
  have b113 : v 113 := u8x3 (d9229 v h) b78 b114 b44 (neg2 b41) b25 b7 (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  exact u2x2 h.g23.c3193 (neg2 b113) b81

theorem d10153 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 163 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u10x0 (d10149 v h) (neg2 b36) b163 b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b38 : v 38 := u9x0 (d10150 v h) (neg2 b58) b189 b11 b163 b153 (neg2 b18) b235 b199
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b44 : ¬ v 44 := u4x2 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b46)
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b4 : v 4 := u8x0 (d10151 v h) b12 b336 b364 (neg2 b212) b11 b3 b2
  have b41 : ¬ v 41 := u9x0 (d10152 v h) b78 b44 (neg2 b46) (neg2 b38) (neg2 b30) b114 b7 (neg2 b1)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  exact u5x5 h.g37.c4778 b27 b132 b168 b51 b240

theorem d10154 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 163 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b11 : v 11 := u11x0 (d10153 v h) (neg2 b6) (neg2 b36) b163 b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b49 : ¬ v 49 := u7x3 (d9993 v h) (neg2 b11) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b194 : v 194 := u7x3 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b230 (neg2 b5) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u5x5 h.g36.c4540 b26 b132 (neg2 b158) (neg2 b194) b240

theorem d10155 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 34 ∨ ¬ v 36 ∨ v 163 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b38 : v 38 := u9x0 (d10150 v h) (neg2 b58) b189 b11 b163 b153 (neg2 b18) b235 b199
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b44 : ¬ v 44 := u4x2 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b46)
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b41 : ¬ v 41 := u9x0 (d10152 v h) b78 b44 (neg2 b46) (neg2 b38) (neg2 b30) b114 b7 (neg2 b1)
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d10156 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b34 : ¬ v 34 := u10x0 (d10149 v h) (neg2 b36) b163 b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u10x0 (d10154 v h) (neg2 b36) b163 b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b11 : v 11 := u10x0 (d10155 v h) b34 (neg2 b36) b163 b3 (neg2 b8) b7 b235 b199 (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b49 : ¬ v 49 := u7x3 (d9993 v h) (neg2 b11) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u7x7 (d10126 v h) b43 b34 b33 (neg2 b127) b6 b153 b2

theorem d10157 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ v 318 ∨ v 346 ∨ v 374 ∨ ¬ v 225 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d10158 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 225 ∨ v 240 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 3 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b27 : ¬ v 27 := u10x4 (d9986 v h) b4 (neg2 b6) (neg2 b225) b3 b168 b240 b132 (neg2 b5) b2
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10159 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 11 ∨ ¬ v 30 ∨ ¬ v 212 ∨ ¬ v 33 ∨ ¬ v 60 ∨ ¬ v 225 ∨ v 240 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 8 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b27 : ¬ v 27 := u10x4 (d9986 v h) b4 (neg2 b6) (neg2 b225) b3 b168 b240 b132 (neg2 b5) b2
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b54 : ¬ v 54 := u4x3 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b51)
  have b62 : ¬ v 62 := u4x3 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b60)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b38 : v 38 := u5x1 h.g41.c5485 b11 b153 b54 b62
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d10160 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 30 ∨ ¬ v 212 ∨ v 312 ∨ v 368 ∨ v 340 ∨ v 365 ∨ v 337 ∨ v 73 ∨ ¬ v 33 ∨ v 35 ∨ ¬ v 60 ∨ ¬ v 225 ∨ v 240 ∨ ¬ v 163 ∨ v 367 ∨ v 311 ∨ v 339 ∨ v 3 ∨ ¬ v 8 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b4 : v 4 := u15x0 (d10159 v h) b11 (neg2 b30) (neg2 b212) (neg2 b33) (neg2 b60) (neg2 b225) b240 (neg2 b6) b3 (neg2 b8) b132 (neg2 b5) b168 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u5x5 h.g16.c1924 b35 b73 b74 b75 b76

theorem d10161 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b44 : v 44 := u5x2 h.g39.c5088 b20 b36 b199 b235
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b35 : ¬ v 35 := u10x0 (d10158 v h) (neg2 b225) b240 (neg2 b34) (neg2 b6) b3 b132 (neg2 b5) b168 (neg2 b1)
  have b33 : v 33 := u7x1 (d10157 v h) b35 b318 b346 b374 (neg2 b225) (neg2 b163)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u4x2 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b60)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b11 : v 11 := u25x0 (d10160 v h) (neg2 b30) (neg2 b212) b312 b368 b340 b365 b337 b73 (neg2 b33) b35 (neg2 b60) (neg2 b225) b240 (neg2 b163) b367 b311 b339 b3 (neg2 b8) b132 (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b30)
  have b49 : ¬ v 49 := u7x3 (d9993 v h) (neg2 b11) b168 b240 b132 (neg2 b5) (neg2 b1)
  exact u4x4 (d8028 v h) b25 b168 b49 b57

theorem d10162 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 11 ∨ v 4 ∨ v 306 ∨ ¬ v 36 ∨ ¬ v 163 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b60 : ¬ v 60 := u4x2 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b62)
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d10163 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 38 ∨ ¬ v 30 ∨ v 189 ∨ ¬ v 17 ∨ v 225 ∨ ¬ v 34 ∨ v 153 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : ¬ v 26 := u4x0 h.g6.c515 (neg2 b30) (neg2 b34) (neg2 b38)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b29 : ¬ v 29 := u4x0 h.g6.c527 (neg2 b30) (neg2 b37) (neg2 b38)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  exact u5x5 h.g41.c5347 b29 b132 b168 b53 b240

theorem d10164 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 282 ∨ v 365 ∨ v 337 ∨ v 281 ∨ ¬ v 17 ∨ v 225 ∨ v 11 ∨ v 35 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 20 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 271 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b248 : ¬ v 248 := u10x3 (d9934 v h) b12 b335 b363 b11 b362 b334 b361 b333 b2
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b240 : v 240 := u13x0 (d10163 v h) (neg2 b38) (neg2 b30) b189 (neg2 b17) b225 (neg2 b34) b153 b132 (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g16.c1924 b35 b73 b74 b75 b76

theorem d10165 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 11 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b36 : v 36 := u10x0 (d10161 v h) (neg2 b34) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b225 : ¬ v 225 := u11x0 (d10162 v h) b11 b4 b306 (neg2 b36) (neg2 b163) (neg2 b127) b3 (neg2 b8) (neg2 b204) b2
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b307 : ¬ v 307 := u23x0 (d10164 v h) b310 b366 b338 b282 b365 b337 b281 (neg2 b17) b225 b11 b35 (neg2 b36) (neg2 b34) b20 b3 (neg2 b8) (neg2 b271) b132 (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : v 45 := u5x2 h.g40.c5305 b21 (neg2 b136) b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  exact u10x10 (d9934 v h) b12 b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2

theorem d10166 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 105 ∨ v 225 ∨ v 11 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 20 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 271 ∨ v 200 ∨ v 109 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b26 : ¬ v 26 := u4x0 h.g6.c515 (neg2 b30) (neg2 b34) (neg2 b38)
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b248 : ¬ v 248 := u10x3 (d9934 v h) b12 b335 b363 b11 b362 b334 b361 b333 b2
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  exact u3x3 h.g29.c3784 (neg2 b203) (neg2 b80) b28

theorem d10167 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u10x0 (d10161 v h) (neg2 b34) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b225 : ¬ v 225 := u11x0 (d10162 v h) b11 b4 b306 (neg2 b36) (neg2 b163) (neg2 b127) b3 (neg2 b8) (neg2 b204) b2
  have b17 : ¬ v 17 := u11x0 (d10165 v h) b11 (neg2 b34) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b212 : ¬ v 212 := u13x0 (d10166 v h) b105 b225 b11 (neg2 b36) (neg2 b34) b20 b3 (neg2 b8) (neg2 b271) b200 b109 b2
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b21 : v 21 := u5x0 h.g40.c5305 (neg2 b136) b45 b199 b235
  have b53 : v 53 := u5x3 h.g40.c5230 b10 (neg2 b136) b45 b230
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b240 : ¬ v 240 := u12x2 (d9117 v h) (neg2 b204) b20 b310 b282 b338 b366 b365 b337 b309 b281 b51
  have b25 : ¬ v 25 := u7x1 (d9892 v h) (neg2 b9) b168 b240 b132 (neg2 b5) (neg2 b1)
  exact u4x4 (d8026 v h) b168 b240 b25 b49

theorem d10169 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 25 ∨ ¬ v 11 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  exact u7x7 (d9993 v h) (neg2 b11) b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b1)

theorem d10170 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 366 ∨ v 338 ∨ v 282 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ v 310 ∨ v 35 ∨ v 283 ∨ v 367 ∨ v 311 ∨ v 339 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u5x5 h.g16.c1924 b35 b73 b74 b75 b76

theorem d10171 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 11 ∨ ¬ v 1 ∨ v 132 ∨ ¬ v 5 ∨ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u7x1 (d10169 v h) b240 (neg2 b11) b132 (neg2 b5) b168 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  exact u4x4 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51) (neg2 b54)

theorem d10172 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 282 ∨ ¬ v 240 ∨ v 310 ∨ v 35 ∨ ¬ v 163 ∨ v 283 ∨ v 367 ∨ v 311 ∨ v 339 ∨ v 20 ∨ ¬ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  exact u15x15 (d10170 v h) (neg2 b240) b366 b338 b282 b365 b337 b309 b281 b310 b35 b283 b367 b311 b339 b20

theorem d10173 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b36 : v 36 := u10x0 (d10161 v h) (neg2 b34) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b11 : v 11 := u10x0 (d10167 v h) (neg2 b34) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b240 : v 240 := u6x0 (d10171 v h) (neg2 b11) (neg2 b1) b132 (neg2 b5) b168
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b19 : v 19 := u12x0 (d10172 v h) b282 (neg2 b240) b310 b35 (neg2 b163) b283 b367 b311 b339 b20 (neg2 b127)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b45 : v 45 := u5x2 h.g40.c5305 b21 (neg2 b136) b199 b235
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d10174 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 33 ∨ ¬ v 60 ∨ ¬ v 225 ∨ v 240 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 271 ∨ v 132 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  exact u15x15 (d10159 v h) b4 b11 (neg2 b30) (neg2 b212) (neg2 b33) (neg2 b60) (neg2 b225) b240 (neg2 b6) b3 (neg2 b8) b132 (neg2 b5) b168 (neg2 b1)

theorem d10175 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u9x0 (d10173 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b44 : v 44 := u5x2 h.g39.c5088 b20 b36 b199 b235
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b4 : v 4 := u13x0 (d10174 v h) (neg2 b33) (neg2 b60) (neg2 b225) b240 (neg2 b6) b3 (neg2 b8) (neg2 b271) b132 (neg2 b5) b168 (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b60)
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b57 : v 57 := u7x2 (d9941 v h) (neg2 b189) (neg2 b8) b308 (neg2 b60) b3 (neg2 b158)
  exact u4x4 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57) (neg2 b60)

theorem d10176 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 11 ∨ v 306 ∨ ¬ v 36 ∨ v 34 ∨ ¬ v 163 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b4 : v 4 := u11x2 (d10162 v h) (neg2 b225) b11 b306 (neg2 b36) (neg2 b163) (neg2 b127) b3 (neg2 b8) (neg2 b204) b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d10177 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b36 : v 36 := u9x0 (d10175 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b306 : ¬ v 306 := u7x0 (d10037 v h) (neg2 b36) (neg2 b8) (neg2 b18) b235 b199 (neg2 b262)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u9x0 (d10173 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b225 : ¬ v 225 := u11x0 (d10176 v h) b11 b306 (neg2 b36) b34 (neg2 b163) (neg2 b127) b3 (neg2 b8) (neg2 b204) b2
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b43 : ¬ v 43 := u6x1 (d10080 v h) (neg2 b136) (neg2 b5) b235 b199 (neg2 b1)
  have b240 : v 240 := u7x3 (d9892 v h) (neg2 b9) (neg2 b25) b168 b132 (neg2 b5) (neg2 b1)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b44 : v 44 := u7x0 (d9105 v h) (neg2 b204) b320 b348 b376 b292 (neg2 b240)
  have b33 : ¬ v 33 := u4x2 h.g6.c507 (neg2 b25) (neg2 b28) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g6.c535 (neg2 b25) (neg2 b28) (neg2 b44)
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  exact u5x5 h.g33.c4143 b3 b122 b41 (neg2 b189) b230

theorem d10178 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b20 : ¬ v 20 := u9x0 (d10147 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b163 : v 163 := u9x0 (d10156 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b36 : v 36 := u9x0 (d10175 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b11 : v 11 := u9x0 (d10177 v h) (neg2 b127) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b240 : v 240 := u6x0 (d10171 v h) (neg2 b11) (neg2 b1) b132 (neg2 b5) b168
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b19 : v 19 := u12x0 (d10172 v h) b282 (neg2 b240) b310 b35 (neg2 b163) b283 b367 b311 b339 b20 (neg2 b127)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b45 : v 45 := u5x2 h.g40.c5305 b21 (neg2 b136) b199 b235
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d10179 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 367 ∨ v 311 ∨ v 339 ∨ ¬ v 34 ∨ v 306 ∨ ¬ v 163 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 271 ∨ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b35 : ¬ v 35 := u10x0 (d10158 v h) (neg2 b225) b240 (neg2 b34) (neg2 b6) b3 b132 (neg2 b5) b168 (neg2 b1)
  have b33 : v 33 := u7x1 (d10157 v h) b35 b318 b346 b374 (neg2 b225) (neg2 b163)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  exact u25x25 (d10160 v h) b11 (neg2 b30) (neg2 b212) b312 b368 b340 b365 b337 b73 (neg2 b33) b35 (neg2 b60) (neg2 b225) b240 (neg2 b163) b367 b311 b339 b3 (neg2 b8) b132 (neg2 b5) b168 (neg2 b18) (neg2 b1)

theorem d10180 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 11 ∨ v 373 ∨ v 345 ∨ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ v 306 ∨ v 3 ∨ ¬ v 8 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7371 (neg2 b212) b38
  have b346 : ¬ v 346 := u3x0 h.g52.c7139 (neg2 b212) b38
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d10181 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 34 ∨ v 127 ∨ ¬ v 18 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10182 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u8x0 (d10178 v h) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b20 : ¬ v 20 := u10x2 (d10140 v h) (neg2 b34) (neg2 b163) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b36 : v 36 := u15x0 (d10179 v h) b367 b311 b339 (neg2 b34) b306 (neg2 b163) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b225 : ¬ v 225 := u11x0 (d10180 v h) b11 b373 b345 b4 (neg2 b36) (neg2 b44) b306 b3 (neg2 b8) b2
  have b189 : v 189 := u5x3 h.g41.c5477 b11 b38 b153 b225
  have b54 : v 54 := u5x3 h.g41.c5483 b11 b38 b153 b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b51 : ¬ v 51 := u12x1 (d10094 v h) b11 (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b46 : ¬ v 46 := u4x3 h.g3.c300 (neg2 b8) (neg2 b12) (neg2 b44)
  have b52 : ¬ v 52 := u4x2 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b54)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b240 : v 240 := u5x4 h.g38.c4850 b27 b35 b43 b51
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b50 : ¬ v 50 := u4x2 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b54)
  have b49 : v 49 := u6x4 (d9029 v h) (neg2 b158) b90 b381 b353 b50
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u5x5 h.g40.c5230 b10 (neg2 b136) b45 b53 b230

theorem d10183 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 9 ∨ ¬ v 11 ∨ v 127 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d10184 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 127 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b240 : v 240 := u6x0 (d10171 v h) (neg2 b11) (neg2 b1) b132 (neg2 b5) b168
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b22 : ¬ v 22 := u7x0 (d10183 v h) (neg2 b9) (neg2 b11) b127 b235 b199 (neg2 b1)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b21 : v 21 := u5x0 h.g40.c5305 (neg2 b136) b45 b199 b235
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17) (neg2 b21)

theorem d10185 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 306 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 271 ∨ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b4 : v 4 := u13x0 (d10174 v h) (neg2 b33) (neg2 b60) (neg2 b225) b240 (neg2 b6) b3 (neg2 b8) (neg2 b271) b132 (neg2 b5) b168 (neg2 b1)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b58 : ¬ v 58 := u4x2 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b60)
  exact u5x5 h.g34.c4422 b2 b34 b153 b189 b58

theorem d10187 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 94 ∨ v 383 ∨ v 355 ∨ v 60 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  exact u8x8 (d9069 v h) (neg2 b204) b60 b94 b383 b355 b382 b354 b93

theorem d10188 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 58 ∨ ¬ v 225 ∨ ¬ v 36 ∨ v 345 ∨ v 373 ∨ v 11 ∨ v 127 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 204 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b4 : v 4 := u11x4 (d10180 v h) (neg2 b225) b11 b373 b345 (neg2 b36) (neg2 b44) b306 b3 (neg2 b8) b2
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b57 : v 57 := u6x0 (d10187 v h) b94 b383 b355 b60 (neg2 b204)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u5x5 h.g16.c1924 b35 b73 b74 b75 b76

theorem d10189 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b127 : ¬ v 127 := u8x0 (d10178 v h) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b11 : ¬ v 11 := u7x0 (d10184 v h) b127 b7 (neg2 b5) b235 b199 (neg2 b1)
  have b34 : ¬ v 34 := u9x1 (d10182 v h) b11 b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b36 : v 36 := u11x0 (d10185 v h) b34 b306 (neg2 b6) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b20 : v 20 := u15x0 (d10188 v h) (neg2 b58) (neg2 b225) (neg2 b36) b345 b373 b11 b127 b3 (neg2 b8) (neg2 b204) (neg2 b18) b235 b199 b2
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b17 : ¬ v 17 := u10x0 (d10144 v h) (neg2 b163) (neg2 b20) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b62 : v 62 := u5x4 h.g41.c5482 b11 b38 b153 (neg2 b212)
  have b176 : ¬ v 176 := u5x2 h.g42.c5594 b22 b127 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b57 : ¬ v 57 := u4x2 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b62)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u6x6 (d10187 v h) b57 b94 b383 b355 b60 (neg2 b204)

theorem d10190 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b127 : ¬ v 127 := u8x0 (d10178 v h) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b11 : ¬ v 11 := u7x0 (d10184 v h) b127 b7 (neg2 b5) b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b34 : ¬ v 34 := u9x1 (d10182 v h) b11 b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b36 : v 36 := u11x0 (d10185 v h) b34 b306 (neg2 b6) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b1)
  have b225 : ¬ v 225 := u8x0 (d10189 v h) b3 (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b240 : v 240 := u7x3 (d9892 v h) (neg2 b9) (neg2 b25) b168 b132 (neg2 b5) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b341 : ¬ v 341 := u3x0 h.g52.c7097 (neg2 b136) b29
  have b369 : ¬ v 369 := u3x0 h.g54.c7329 (neg2 b136) b29
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b33 : ¬ v 33 := u4x2 h.g6.c507 (neg2 b25) (neg2 b28) (neg2 b36)
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d10191 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : v 3 := u7x0 (d10190 v h) (neg2 b8) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u8x0 (d9982 v h) (neg2 b36) b163 (neg2 b3) (neg2 b8) (neg2 b17) b235 b199
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : ¬ v 212 := u10x1 (d10129 v h) b12 b336 b364 b11 b362 b334 b361 b333 b2
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d10192 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 34 ∨ v 11 ∨ v 3 ∨ v 307 ∨ v 275 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d10193 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 163 ∨ ¬ v 34 ∨ v 3 ∨ v 307 ∨ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 267 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b35 : ¬ v 35 := u10x0 (d10158 v h) (neg2 b225) b240 (neg2 b34) (neg2 b6) b3 b132 (neg2 b5) b168 (neg2 b1)
  have b33 : v 33 := u7x1 (d10157 v h) b35 b318 b346 b374 (neg2 b225) (neg2 b163)
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b266 : ¬ v 266 := u5x2 (d9410 v h) (neg2 b306) (neg2 b262) (neg2 b18) (neg2 b158)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d10194 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 11 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u6x0 (d10191 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b43 : ¬ v 43 := u6x1 (d10080 v h) (neg2 b136) (neg2 b5) b235 b199 (neg2 b1)
  have b25 : ¬ v 25 := u7x1 (d9892 v h) (neg2 b9) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4796 b132 b43 b51 b240
  have b29 : v 29 := u5x0 h.g41.c5347 b132 b168 b53 b240
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d10195 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 163 ∨ ¬ v 44 ∨ v 34 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b20 : v 20 := u5x0 h.g39.c5070 b36 b163 b199 b235
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u4x4 (d7988 v h) (neg2 b225) b3 (neg2 b189) b41

theorem d10197 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 6 ∨ v 240 ∨ v 34 ∨ ¬ v 12 ∨ ¬ v 4 ∨ v 132 ∨ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u4x2 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b30)
  have b27 : ¬ v 27 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b30)
  have b50 : v 50 := u5x3 h.g36.c4588 b26 b34 b168 b240
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  exact u4x4 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d10198 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 240 ∨ v 34 ∨ ¬ v 12 ∨ ¬ v 4 ∨ v 132 ∨ v 168 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u8x0 (d10197 v h) (neg2 b6) b240 b34 (neg2 b12) (neg2 b4) b132 b168
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  have b51 : ¬ v 51 := u4x2 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b54)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  exact u5x5 h.g37.c4778 b27 b132 b168 b51 b240

theorem d10199 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 36 ∨ v 6 ∨ ¬ v 44 ∨ v 34 ∨ ¬ v 127 ∨ v 153 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  exact u7x7 (d10126 v h) b43 b34 b33 (neg2 b127) b6 b153 b2

theorem d10200 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 41 ∨ v 240 ∨ ¬ v 38 ∨ ¬ v 12 ∨ ¬ v 4 ∨ v 3 ∨ v 132 ∨ v 168 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b194 : v 194 := u5x3 h.g33.c4141 b3 b122 b41 (neg2 b225)
  have b49 : v 49 := u5x3 h.g33.c4147 b3 b122 b41 (neg2 b225)
  have b26 : v 26 := u5x0 h.g36.c4594 b34 (neg2 b158) (neg2 b194) b240
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  exact u4x4 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49) (neg2 b54)

theorem d10201 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 240 ∨ v 230 ∨ ¬ v 38 ∨ ¬ v 12 ∨ ¬ v 4 ∨ v 3 ∨ v 132 ∨ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : ¬ v 225 := u10x0 (d10200 v h) b41 b240 (neg2 b38) (neg2 b12) (neg2 b4) b3 b132 b168 b122
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  exact u5x5 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194) b225

theorem d10202 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 127 ∨ v 3 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : ¬ v 8 := u6x0 (d10191 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u5x2 (d9410 v h) (neg2 b306) (neg2 b262) (neg2 b18) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b38 : v 38 := u5x1 h.g42.c5648 b22 (neg2 b176) b199 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b6 : ¬ v 6 := u8x0 (d10198 v h) b240 b34 (neg2 b12) (neg2 b4) b132 b168 (neg2 b158)
  have b41 : v 41 := u10x0 (d10201 v h) b240 b230 (neg2 b38) (neg2 b12) (neg2 b4) b3 b132 b168 b2
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b36 : ¬ v 36 := u9x1 (d10199 v h) (neg2 b41) b6 (neg2 b44) b34 (neg2 b127) b153 (neg2 b5) (neg2 b1)
  exact u12x12 (d10195 v h) b36 b163 (neg2 b44) b34 (neg2 b17) b3 (neg2 b204) b7 (neg2 b18) b235 b199 b2

theorem d10203 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u6x0 (d10191 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b11 : v 11 := u7x1 (d10194 v h) (neg2 b308) b7 (neg2 b5) b235 b199 (neg2 b1)
  exact u6x6 (d10171 v h) b240 (neg2 b11) (neg2 b1) b132 (neg2 b5) b168

theorem d10204 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b308 : ¬ v 308 := u6x0 (d10203 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u6x0 (d10191 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b266 : ¬ v 266 := u5x2 (d9410 v h) (neg2 b306) (neg2 b262) (neg2 b18) (neg2 b158)
  have b127 : ¬ v 127 := u8x1 (d10202 v h) (neg2 b306) b3 b7 (neg2 b5) b235 b199 (neg2 b1)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d10205 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u6x0 (d10191 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : ¬ v 308 := u6x0 (d10203 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b3 : v 3 := u6x0 (d10204 v h) b7 (neg2 b5) b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  exact u3x3 h.g48.c6804 (neg2 b306) (neg2 b158) b4

theorem d10206 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 41 ∨ v 34 ∨ v 33 ∨ v 3 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b194 : v 194 := u5x3 h.g33.c4141 b3 b122 b41 (neg2 b225)
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d10207 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b11 : ¬ v 11 := u7x0 (d10119 v h) (neg2 b36) b163 (neg2 b7) b235 b199 (neg2 b1)
  have b4 : v 4 := u12x0 (d10124 v h) b11 (neg2 b36) (neg2 b17) (neg2 b127) b163 b6 (neg2 b5) b3 (neg2 b7) b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b36)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b43 : v 43 := u7x0 (d10126 v h) b34 b33 (neg2 b127) b6 b153 b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b225 : ¬ v 225 := u6x0 (d10206 v h) b41 b34 b33 b3 b122
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10209 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 230 ∨ ¬ v 204 ∨ v 292 ∨ ¬ v 17 ∨ ¬ v 127 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b294 : ¬ v 294 := u3x0 h.g47.c6704 (neg2 b230) b42
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d10210 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 204 ∨ ¬ v 17 ∨ ¬ v 127 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d10211 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 127 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b11 : ¬ v 11 := u7x0 (d10119 v h) (neg2 b36) b163 (neg2 b7) b235 b199 (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b275 : v 275 := u9x5 (d10192 v h) b163 (neg2 b34) b11 b3 b307 b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4196 b3 b33 b194 b57
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b230 : ¬ v 230 := u10x1 (d10209 v h) (neg2 b41) (neg2 b204) b292 (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  exact u5x5 h.g38.c4956 b8 b122 b44 (neg2 b204) b230

theorem d10212 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 127 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b269 : v 269 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : v 27 := u3x2 h.g45.c6499 (neg2 b269) (neg2 b127)
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d10213 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 57 ∨ v 113 ∨ v 240 ∨ ¬ v 248 ∨ ¬ v 271 ∨ ¬ v 163 ∨ ¬ v 127 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u5x3 h.g33.c4148 b3 b122 b41 b57
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b26 : v 26 := u3x2 h.g45.c6514 (neg2 b271) (neg2 b194)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4805 (neg2 b127) b168 b51 b240
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b160 : v 160 := u9x3 (d9851 v h) b59 b159 (neg2 b248) b57 b113 b35 b114 (neg2 b163)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b42 : ¬ v 42 := u4x0 h.g8.c737 (neg2 b44) (neg2 b58) (neg2 b60)
  exact u3x3 h.g22.c3107 (neg2 b102) (neg2 b86) b42

theorem d10214 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 240 ∨ ¬ v 248 ∨ ¬ v 127 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u4x0 (d10212 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b163 : v 163 := u8x0 (d10211 v h) (neg2 b127) (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b44 : ¬ v 44 := u14x0 (d10213 v h) b57 b113 b240 (neg2 b248) (neg2 b271) (neg2 b163) (neg2 b127) (neg2 b34) b3 (neg2 b7) (neg2 b5) b168 (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c5088 b20 b44 b199 b235
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4958 b8 b122 b44 (neg2 b204)
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b41 : v 41 := u5x2 h.g33.c4196 b3 b33 b194 b57
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b292 : v 292 := u10x3 (d10209 v h) (neg2 b41) (neg2 b230) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  exact u3x3 h.g47.c6689 (neg2 b292) (neg2 b127) b43

theorem d10215 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 349 ∨ v 377 ∨ v 293 ∨ ¬ v 230 ∨ v 348 ∨ v 376 ∨ v 292 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b294 : ¬ v 294 := u3x0 h.g47.c6704 (neg2 b230) b42
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d10216 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 194 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 248 ∨ ¬ v 34 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c263 (neg2 b4) (neg2 b34) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c627 (neg2 b34) (neg2 b38) (neg2 b42)
  exact u5x5 h.g41.c5523 b12 b122 b46 b194 (neg2 b248)

theorem d10217 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 42 ∨ v 189 ∨ ¬ v 4 ∨ ¬ v 60 ∨ ¬ v 41 ∨ v 225 ∨ ¬ v 248 ∨ ¬ v 34 ∨ v 153 ∨ ¬ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b38 : ¬ v 38 := u7x0 (d10216 v h) b194 (neg2 b42) (neg2 b4) (neg2 b248) (neg2 b34) b122
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5657 b22 b38 b46 b199 b235

theorem d10218 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 34 ∨ v 306 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b163 : v 163 := u8x0 (d10211 v h) (neg2 b127) (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b269 : ¬ v 269 := u4x0 (d10212 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b17 : ¬ v 17 := u10x0 (d10214 v h) b240 (neg2 b248) (neg2 b127) (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b60 : v 60 := u5x4 h.g38.c4958 b8 b122 b44 (neg2 b204)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  have b20 : ¬ v 20 := u14x0 (d10217 v h) (neg2 b42) b189 (neg2 b4) (neg2 b60) (neg2 b41) b225 (neg2 b248) (neg2 b34) b153 (neg2 b7) b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u5x1 h.g39.c5061 b20 b44 b199 b235
  have b36 : v 36 := u5x1 h.g39.c5088 b20 b44 b199 b235
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  exact u7x7 (d10216 v h) (neg2 b38) b194 (neg2 b42) (neg2 b4) (neg2 b248) (neg2 b34) b122

theorem d10219 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 11 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 269 ∨ ¬ v 163 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b269 : v 269 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b240 : v 240 := u5x4 h.g38.c4841 b27 b35 (neg2 b163) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  exact u8x8 (d9032 v h) (neg2 b158) (neg2 b240) b52 b379 b351 b323 b50 b295

theorem d10220 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 269 ∨ v 204 ∨ ¬ v 163 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b269 : v 269 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : ¬ v 276 := u12x0 (d10219 v h) b11 b41 (neg2 b17) (neg2 b269) (neg2 b163) (neg2 b34) b3 (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b57 : v 57 := u5x4 h.g33.c4196 b3 b33 b41 b194
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b4 : v 4 := u6x3 (d10002 v h) (neg2 b230) b11 b305 b273 b2
  have b35 : v 35 := u5x1 h.g38.c4828 b27 b168 b204 b59
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d10221 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 204 ∨ v 127 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b11 : v 11 := u13x0 (d10220 v h) b41 (neg2 b17) (neg2 b269) b204 (neg2 b163) (neg2 b34) b3 (neg2 b7) (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10222 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 11 ∨ v 44 ∨ v 273 ∨ ¬ v 132 ∨ v 8 ∨ v 305 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  exact u5x5 h.g38.c4980 b8 (neg2 b132) b44 b194 b230

theorem d10223 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 44 ∨ v 43 ∨ v 27 ∨ ¬ v 132 ∨ v 204 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 8 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b240 : v 240 := u5x4 h.g38.c4826 b27 b35 b168 b204
  have b59 : v 59 := u5x4 h.g38.c4846 b27 b35 b43 b204
  have b194 : v 194 := u5x3 h.g38.c4981 b8 (neg2 b132) b44 (neg2 b240)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d10224 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 127 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b17 : ¬ v 17 := u9x0 (d10221 v h) b204 b127 (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b4 : ¬ v 4 := u12x0 (d10223 v h) b44 b43 b27 (neg2 b132) b204 (neg2 b6) (neg2 b34) b8 (neg2 b5) b168 (neg2 b1)
  have b11 : v 11 := u8x1 (d10222 v h) b4 b44 b273 (neg2 b132) b8 b305 b2
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10225 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ v 127 ∨ ¬ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d10226 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 299 ∨ v 383 ∨ v 327 ∨ v 355 ∨ v 60 ∨ v 326 ∨ v 298 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b382 : ¬ v 382 := u3x0 h.g56.c7436 (neg2 b132) b60
  have b354 : ¬ v 354 := u3x0 h.g53.c7204 (neg2 b132) b60
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d10227 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 9 ∨ v 43 ∨ v 41 ∨ ¬ v 17 ∨ v 240 ∨ v 225 ∨ ¬ v 248 ∨ ¬ v 204 ∨ ¬ v 163 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b57 : v 57 := u5x4 h.g33.c4196 b3 b33 b41 b194
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b4 : v 4 := u6x3 (d10002 v h) (neg2 b230) b11 b305 b273 b2
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b132 : ¬ v 132 := u9x0 (d10226 v h) b299 b383 b327 b355 b60 b326 b298 (neg2 b204)
  have b29 : v 29 := u5x0 h.g41.c5344 b132 b168 (neg2 b208) b240
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  exact u8x8 (d8989 v h) b240 b35 b51 b49 b43 b41 (neg2 b5) (neg2 b1)

theorem d10228 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 240 ∨ v 225 ∨ ¬ v 248 ∨ v 127 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b204 : v 204 := u8x0 (d10224 v h) b127 (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u7x0 (d10225 v h) (neg2 b17) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b11 : v 11 := u17x0 (d10227 v h) b9 b43 b41 (neg2 b17) b240 b225 (neg2 b248) (neg2 b204) (neg2 b163) (neg2 b34) b3 (neg2 b7) (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10229 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 41 ∨ v 127 ∨ ¬ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d10230 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 306 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u8x0 (d10218 v h) (neg2 b34) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b204 : v 204 := u8x0 (d10224 v h) b127 (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b17 : ¬ v 17 := u11x0 (d10228 v h) b240 b225 (neg2 b248) b127 (neg2 b34) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b60 : v 60 := u5x4 h.g38.c4958 b8 b122 b44 (neg2 b204)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b42 : ¬ v 42 := u14x1 (d10217 v h) (neg2 b20) b189 (neg2 b4) (neg2 b60) (neg2 b41) b225 (neg2 b248) (neg2 b34) b153 (neg2 b7) b235 b199 (neg2 b1)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b294 : ¬ v 294 := u3x0 h.g47.c6704 (neg2 b230) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b9 : ¬ v 9 := u7x0 (d10229 v h) (neg2 b41) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b33 : ¬ v 33 := u4x0 h.g7.c620 (neg2 b37) (neg2 b41) (neg2 b45)
  have b113 : v 113 := u9x5 (d9851 v h) b59 b159 (neg2 b248) b160 b57 b35 b114 (neg2 b163)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  exact u2x2 h.g23.c3193 (neg2 b113) b81

theorem d10231 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 194 ∨ ¬ v 204 ∨ ¬ v 127 ∨ v 8 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  exact u10x10 (d10209 v h) (neg2 b41) (neg2 b230) (neg2 b204) b292 (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)

theorem d10232 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 306 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u7x0 (d10230 v h) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b269 : ¬ v 269 := u4x0 (d10212 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4805 b27 (neg2 b127) b168 b240
  have b17 : ¬ v 17 := u10x0 (d10231 v h) b194 (neg2 b204) (neg2 b127) b8 b3 (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b163 : v 163 := u4x1 (d7993 v h) b235 b199 b17
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10233 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 285 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 163 ∨ v 34 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b240 : v 240 := u5x4 h.g36.c4582 b26 b34 b168 b204
  have b230 : ¬ v 230 := u5x4 h.g36.c4592 b26 b34 (neg2 b158) b204
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b36 : v 36 := u13x5 (d9402 v h) (neg2 b194) b78 b344 b288 b372 b285 b369 b341 b370 b286 b342 b26
  have b33 : v 33 := u6x3 (d10206 v h) (neg2 b225) b41 b34 b3 b122
  exact u4x4 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33) (neg2 b36)

theorem d10234 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 306 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b127 : ¬ v 127 := u7x0 (d10232 v h) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u7x0 (d10230 v h) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b9 : ¬ v 9 := u7x0 (d10225 v h) (neg2 b17) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b204 : v 204 := u13x0 (d10233 v h) b285 b41 (neg2 b17) (neg2 b163) b34 b3 (neg2 b7) (neg2 b5) b168 (neg2 b18) b272 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b25 : v 25 := u4x3 (d8023 v h) b168 b240 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b52 : ¬ v 52 := u4x3 h.g8.c709 (neg2 b42) (neg2 b44) (neg2 b50)
  exact u9x9 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35 b27

theorem d10235 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 33 ∨ v 34 ∨ v 153 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d10236 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 132 ∨ v 44 ∨ v 34 ∨ v 8 ∨ v 153 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b230 : v 230 := u5x4 h.g38.c4980 b8 (neg2 b132) b44 b194
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10237 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 20 ∨ v 44 ∨ v 34 ∨ v 8 ∨ v 153 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b33 : v 33 := u7x0 (d10236 v h) (neg2 b132) b44 b34 b8 b153 b2
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b240 : v 240 := u5x4 h.g38.c4826 b27 b35 b168 b204
  have b52 : v 52 := u5x3 h.g38.c4987 b8 (neg2 b132) b44 (neg2 b240)
  have b194 : v 194 := u5x3 h.g38.c4981 b8 (neg2 b132) b44 (neg2 b240)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b52)
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10238 (v : Nat → Prop) (h : Inputs v) : v 306 ∨ v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : ¬ v 306 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u7x0 (d10230 v h) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u7x0 (d10232 v h) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b17 : ¬ v 17 := u7x0 (d10234 v h) b306 b3 (neg2 b5) b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b204 : v 204 := u12x0 (d10237 v h) (neg2 b20) b44 b34 b8 b153 (neg2 b7) (neg2 b5) b168 (neg2 b18) b272 (neg2 b1)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4958 b8 b122 b44 (neg2 b204)
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d10239 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : ¬ v 8 := u6x0 (d10207 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b306 : v 306 := u6x0 (d10238 v h) b3 (neg2 b5) b235 b199 (neg2 b1)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u5x2 (d9410 v h) (neg2 b306) (neg2 b262) (neg2 b18) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b38 : v 38 := u5x1 h.g42.c5648 b22 (neg2 b176) b199 b235
  have b269 : ¬ v 269 := u4x0 (d10212 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b194 : v 194 := u10x1 (d10231 v h) (neg2 b17) (neg2 b204) (neg2 b127) b8 b3 (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4434 b2 b34 (neg2 b158) (neg2 b194)
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b26 : v 26 := u3x2 h.g45.c6514 (neg2 b271) (neg2 b194)
  have b33 : v 33 := u5x1 (d10235 v h) (neg2 b194) b34 b153 b2
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b54 : v 54 := u5x3 h.g42.c5674 b30 b132 b168 b62
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  exact u4x4 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49) (neg2 b54)

theorem d10240 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b7 : v 7 := u5x0 (d10205 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b3 : v 3 := u5x0 (d10239 v h) (neg2 b5) b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b17 : v 17 := u4x3 (d7993 v h) b235 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b269 : ¬ v 269 := u4x0 (d10212 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b11 : ¬ v 11 := u7x0 (d10119 v h) (neg2 b36) b163 (neg2 b7) b235 b199 (neg2 b1)
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b43 : v 43 := u5x2 h.g37.c4763 b6 b35 b194 b230
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d10241 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 212 ∨ v 189 ∨ ¬ v 35 ∨ v 336 ∨ v 364 ∨ ¬ v 60 ∨ v 4 ∨ ¬ v 8 ∨ v 3 ∨ ¬ v 6 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b62 : ¬ v 62 := u4x3 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b60)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  exact u5x5 h.g41.c5479 b11 b38 b153 b189 b62

theorem d10242 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b41 : v 41 := u6x1 (d10117 v h) (neg2 b225) b4 b33 b3 b2
  have b35 : v 35 := u7x0 (d10157 v h) b33 b318 b346 b374 (neg2 b225) (neg2 b163)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u7x0 (d9941 v h) (neg2 b8) b57 b308 (neg2 b60) b3 (neg2 b158)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u12x0 (d10241 v h) (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10243 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 240 ∨ ¬ v 30 ∨ ¬ v 225 ∨ ¬ v 17 ∨ v 132 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u4x2 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b30)
  have b26 : ¬ v 26 := u4x2 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b30)
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d10244 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 4 ∨ ¬ v 212 ∨ v 336 ∨ v 364 ∨ ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 8 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c117 (neg2 b1) (neg2 b41) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c300 (neg2 b8) (neg2 b44) (neg2 b46)
  exact u8x8 (d10151 v h) b4 b12 b336 b364 (neg2 b212) b11 b3 b2

theorem d10245 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ v 189 ∨ ¬ v 225 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 132 ∨ v 153 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b25 : ¬ v 25 := u4x2 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b30)
  have b26 : ¬ v 26 := u4x2 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b30)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b49 : v 49 := u4x2 (d8027 v h) b168 b25 (neg2 b225)
  have b58 : ¬ v 58 := u4x2 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b62)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g36.c4545 b26 b132 (neg2 b158) b50 b58

theorem d10246 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 132 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b22 : ¬ v 22 := u11x0 (d10245 v h) (neg2 b30) b189 (neg2 b225) (neg2 b17) (neg2 b34) b132 b153 b168 (neg2 b18) (neg2 b1)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b4 : v 4 := u10x1 (d10244 v h) (neg2 b46) (neg2 b212) b336 b364 (neg2 b41) (neg2 b44) (neg2 b8) b3 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d10247 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : ¬ v 20 := u9x0 (d10242 v h) (neg2 b8) (neg2 b17) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b225 : ¬ v 225 := u11x0 (d10246 v h) (neg2 b41) (neg2 b44) (neg2 b8) (neg2 b17) (neg2 b34) b132 b3 b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b11 : v 11 := u12x0 (d10094 v h) (neg2 b51) (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10248 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 41 ∨ v 43 ∨ ¬ v 8 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 204 ∨ v 7 ∨ v 3 ∨ ¬ v 6 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b4 : v 4 := u6x2 (d10117 v h) (neg2 b225) b41 b33 b3 b2
  have b189 : ¬ v 189 := u4x2 (d7988 v h) (neg2 b225) b3 b41
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b59 : v 59 := u5x4 h.g36.c4684 b5 b35 b43 b189
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d10249 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : ¬ v 20 := u9x0 (d10242 v h) (neg2 b8) (neg2 b17) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b41 : ¬ v 41 := u9x0 (d10247 v h) (neg2 b8) (neg2 b17) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u12x0 (d10248 v h) b41 b43 (neg2 b8) b33 (neg2 b34) (neg2 b204) b7 b3 (neg2 b6) b5 b2
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10250 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10251 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 248 ∨ ¬ v 17 ∨ v 275 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b11 : ¬ v 11 := u6x0 (d10250 v h) (neg2 b41) (neg2 b17) b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d10252 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 41 ∨ v 38 ∨ v 240 ∨ v 225 ∨ ¬ v 248 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 132 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5478 b38 b153 b189 (neg2 b248)
  have b26 : v 26 := u3x2 h.g45.c6514 (neg2 b271) (neg2 b194)
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b55 : ¬ v 55 := u4x3 h.g7.c661 (neg2 b35) (neg2 b39) (neg2 b51)
  exact u5x5 h.g43.c5997 b31 b132 b168 b55 b240

theorem d10253 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u8x0 (d10249 v h) (neg2 b17) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b41 : ¬ v 41 := u7x0 (d10251 v h) (neg2 b248) (neg2 b17) b275 b235 b199 (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b230 : v 230 := u13x0 (d10252 v h) b41 b38 b240 b225 (neg2 b248) (neg2 b17) (neg2 b34) b132 b3 b235 b199 (neg2 b1)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  exact u9x9 (d10215 v h) b42 b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)

theorem d10254 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u7x0 (d10253 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : v 11 := u13x1 (d10130 v h) (neg2 b225) b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b12 : ¬ v 12 := u4x1 h.g2.c216 (neg2 b8) (neg2 b20) (neg2 b22)
  have b62 : ¬ v 62 := u4x3 h.g6.c496 (neg2 b20) (neg2 b22) (neg2 b60)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d10255 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 38 ∨ v 4 ∨ v 189 ∨ ¬ v 212 ∨ v 336 ∨ v 364 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 7 ∨ v 3 ∨ ¬ v 163 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b60 : ¬ v 60 := u4x2 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b62)
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b36 : v 36 := u5x1 h.g38.c4913 b7 b153 (neg2 b204) b60
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d10256 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 225 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b20 : ¬ v 20 := u8x0 (d10254 v h) (neg2 b8) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b17 : ¬ v 17 := u7x0 (d10253 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b46 : ¬ v 46 := u10x0 (d10244 v h) b4 (neg2 b212) b336 b364 (neg2 b41) (neg2 b44) (neg2 b8) b3 (neg2 b1)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b26 : ¬ v 26 := u4x2 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b30)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b11 : v 11 := u14x0 (d10255 v h) b38 b4 b189 (neg2 b212) b336 b364 (neg2 b8) (neg2 b204) b7 b3 (neg2 b163) b5 b2
  have b25 : ¬ v 25 := u4x2 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b30)
  have b9 : ¬ v 9 := u7x1 (d10183 v h) (neg2 b22) (neg2 b11) b127 b235 b199 (neg2 b1)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  have b28 : ¬ v 28 := u4x2 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b30)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b36 : v 36 := u11x6 (d9987 v h) b28 b78 b370 b342 b344 b372 b369 b341 b77 (neg2 b204)
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d10257 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b4 : v 4 := u9x0 (d10256 v h) (neg2 b225) (neg2 b8) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d10258 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u7x0 (d10253 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b20 : ¬ v 20 := u8x0 (d10254 v h) (neg2 b8) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b225 : ¬ v 225 := u8x0 (d10257 v h) (neg2 b8) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b375 : ¬ v 375 := u3x0 h.g55.c7379 (neg2 b248) b38
  have b347 : ¬ v 347 := u3x0 h.g52.c7147 (neg2 b248) b38
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d10259 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 36 ∨ ¬ v 34 ∨ v 127 ∨ ¬ v 18 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d10260 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 37 ∨ v 38 ∨ v 225 ∨ ¬ v 248 ∨ ¬ v 41 ∨ v 153 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u5x0 h.g41.c5478 b38 b153 b189 (neg2 b248)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u7x0 (d10183 v h) (neg2 b9) (neg2 b11) b127 b235 b199 (neg2 b1)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10261 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 4 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b17 : ¬ v 17 := u7x0 (d10253 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u7x0 (d10258 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b189 : v 189 := u10x0 (d10260 v h) b37 b38 b225 (neg2 b248) (neg2 b41) b153 b235 b199 (neg2 b1)
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b54 : v 54 := u5x3 h.g41.c5483 b11 b38 b153 b225
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b51 : ¬ v 51 := u4x2 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b54)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b35 : v 35 := u5x1 h.g36.c4679 b5 (neg2 b163) b51 b225
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b21 : v 21 := u5x0 h.g40.c5305 (neg2 b136) b45 b199 b235
  have b53 : v 53 := u5x3 h.g41.c5392 b29 (neg2 b136) b45 b240
  exact u4x4 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d10262 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b17 : ¬ v 17 := u7x0 (d10253 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u7x0 (d10258 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b189 : v 189 := u10x0 (d10260 v h) b37 b38 b225 (neg2 b248) (neg2 b41) b153 b235 b199 (neg2 b1)
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b11 : v 11 := u8x0 (d10261 v h) b4 (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b50 : ¬ v 50 := u10x3 (d10093 v h) (neg2 b11) (neg2 b25) (neg2 b41) b240 b127 b132 b235 b199 (neg2 b1)
  have b12 : v 12 := u9x0 (d9154 v h) b46 (neg2 b248) b363 b335 b362 b334 b3 b42
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b51 : ¬ v 51 := u4x2 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b54)
  have b35 : v 35 := u5x1 h.g36.c4679 b5 (neg2 b163) b51 b225
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d10263 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b17 : ¬ v 17 := u7x0 (d10253 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b8 : ¬ v 8 := u7x0 (d10258 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7379 (neg2 b248) b38
  have b347 : ¬ v 347 := u3x0 h.g52.c7147 (neg2 b248) b38
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b189 : v 189 := u10x0 (d10260 v h) b37 b38 b225 (neg2 b248) (neg2 b41) b153 b235 b199 (neg2 b1)
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b4 : v 4 := u7x0 (d10262 v h) (neg2 b34) b7 b3 b235 b199 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d10264 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 225 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b36 : v 36 := u9x0 (d10145 v h) b34 b306 (neg2 b20) b3 (neg2 b204) b7 (neg2 b18) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b11 : ¬ v 11 := u6x0 (d10250 v h) (neg2 b41) (neg2 b17) b235 b199 (neg2 b1)
  exact u14x14 (d10141 v h) (neg2 b225) b11 (neg2 b36) (neg2 b17) b34 (neg2 b163) (neg2 b20) b3 (neg2 b8) (neg2 b204) (neg2 b18) b235 b199 b2

theorem d10265 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 225 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b17 : ¬ v 17 := u9x0 (d10264 v h) (neg2 b20) (neg2 b41) (neg2 b225) b7 b3 b235 b199 (neg2 b1)
  have b11 : v 11 := u13x1 (d10130 v h) (neg2 b225) b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d10266 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 225 ∨ v 345 ∨ v 373 ∨ ¬ v 204 ∨ v 7 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b36 : ¬ v 36 := u15x3 (d10188 v h) b20 (neg2 b58) (neg2 b225) b345 b373 b11 b127 b3 (neg2 b8) (neg2 b204) (neg2 b18) b235 b199 b2
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g4.c345 (neg2 b8) (neg2 b58) (neg2 b60)
  have b35 : ¬ v 35 := u12x3 (d10241 v h) b11 (neg2 b212) b189 b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  exact u5x5 h.g36.c4675 b5 b35 (neg2 b163) b189 b59

theorem d10267 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 225 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b20 : ¬ v 20 := u8x0 (d10265 v h) (neg2 b41) (neg2 b225) b7 b3 b235 b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b11 : v 11 := u14x0 (d10266 v h) b20 (neg2 b58) (neg2 b225) b345 b373 (neg2 b204) b7 b3 b5 (neg2 b18) b235 b199 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b17 : ¬ v 17 := u6x2 (d10250 v h) (neg2 b11) (neg2 b41) b235 b199 (neg2 b1)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b12 : v 12 := u5x0 h.g41.c5525 b122 b46 (neg2 b212) b230
  have b19 : ¬ v 19 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b22)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d10268 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b41 : ¬ v 41 := u7x0 (d10267 v h) (neg2 b225) b7 b3 b235 b199 (neg2 b1)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b36 : v 36 := u5x1 h.g38.c4913 b7 b153 (neg2 b204) b60
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d10269 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u6x0 (d10268 v h) b7 b3 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b17 : ¬ v 17 := u7x2 (d10251 v h) (neg2 b41) (neg2 b248) b275 b235 b199 (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b283 : ¬ v 283 := u3x0 h.g46.c6612 (neg2 b189) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 (d8710 v h) b17 b35 b5
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b11 : v 11 := u12x0 (d10094 v h) (neg2 b51) (neg2 b248) b363 b335 (neg2 b36) b3 b362 b334 (neg2 b6) (neg2 b8) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b240 : v 240 := u10x4 (d10093 v h) (neg2 b11) (neg2 b25) (neg2 b41) (neg2 b50) b127 b132 b235 b199 (neg2 b1)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b12 : v 12 := u5x0 h.g41.c5523 b122 b46 b194 (neg2 b248)
  have b20 : v 20 := u15x14 (d10170 v h) (neg2 b240) b366 b338 b282 b365 b337 b309 b281 b310 b35 b283 b367 b311 b339
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d10270 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u6x0 (d10268 v h) b7 b3 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b8 : ¬ v 8 := u7x0 (d10269 v h) (neg2 b41) b7 b3 b235 b199 (neg2 b1)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b11 : ¬ v 11 := u10x0 (d10093 v h) (neg2 b25) (neg2 b41) (neg2 b50) b240 b127 b132 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b21 : v 21 := u5x0 h.g40.c5305 (neg2 b136) b45 b199 b235
  have b53 : v 53 := u5x3 h.g41.c5392 b29 (neg2 b136) b45 b240
  exact u4x4 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d10271 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b34 : ¬ v 34 := u6x0 (d10263 v h) b7 b3 b235 b199 (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b225 : ¬ v 225 := u6x0 (d10268 v h) b7 b3 b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b41 : ¬ v 41 := u6x0 (d10270 v h) b7 b3 b235 b199 (neg2 b1)
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b35 : v 35 := u5x1 h.g36.c4679 b5 (neg2 b163) b51 b225
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  exact u5x5 h.g37.c4789 b27 b132 (neg2 b163) b51 b59

theorem d10272 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10273 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 225 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b52)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10274 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 11 ∨ v 273 ∨ ¬ v 20 ∨ v 44 ∨ ¬ v 7 ∨ v 3 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b52 : ¬ v 52 := u6x0 (d10273 v h) (neg2 b225) (neg2 b20) (neg2 b7) (neg2 b18) (neg2 b1)
  have b8 : v 8 := u5x0 h.g38.c4959 b122 b44 b52 b230
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  exact u13x13 (d10130 v h) (neg2 b225) b11 b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2

theorem d10275 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 34 ∨ v 11 ∨ v 17 ∨ ¬ v 20 ∨ v 3 ∨ v 5 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b189 : v 189 := u12x1 (d10131 v h) b11 (neg2 b34) b17 (neg2 b20) b5 b3 (neg2 b8) (neg2 b18) b235 b199 b2
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  exact u13x13 (d10133 v h) (neg2 b189) b11 b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2

theorem d10276 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 8 ∨ v 36 ∨ v 11 ∨ v 273 ∨ v 44 ∨ v 305 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  exact u5x5 h.g39.c5007 b8 b36 b44 b194 b230

theorem d10277 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 41 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b7 : v 7 := u5x0 (d10271 v h) b3 b235 b199 (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b9 : ¬ v 9 := u7x0 (d10229 v h) (neg2 b41) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b11 : ¬ v 11 := u6x0 (d10272 v h) (neg2 b41) (neg2 b7) b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u12x0 (d10274 v h) b11 b273 (neg2 b20) b44 (neg2 b7) b3 b306 (neg2 b163) b5 (neg2 b18) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b8 : ¬ v 8 := u11x0 (d10275 v h) (neg2 b34) b11 b17 (neg2 b20) b3 b5 (neg2 b18) b235 b199 b2
  have b4 : v 4 := u8x0 (d10276 v h) b8 b36 b11 b273 b44 b305 b2
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b60 : v 60 := u5x4 h.g39.c5009 b8 b36 b44 b194
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d10278 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 189 ∨ v 11 ∨ v 17 ∨ ¬ v 20 ∨ v 3 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  exact u13x13 (d10133 v h) (neg2 b189) b11 b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2

theorem d10279 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d10271 v h) b3 b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b9 : ¬ v 9 := u7x0 (d10229 v h) (neg2 b41) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b11 : ¬ v 11 := u6x0 (d10272 v h) (neg2 b41) (neg2 b7) b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u12x0 (d10274 v h) b11 b273 (neg2 b20) b44 (neg2 b7) b3 b306 (neg2 b163) b5 (neg2 b18) (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10277 v h) (neg2 b41) b3 b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b8 : ¬ v 8 := u11x0 (d10278 v h) (neg2 b189) b11 b17 (neg2 b20) b3 b306 (neg2 b163) b5 (neg2 b18) b2
  have b60 : v 60 := u5x4 h.g38.c4955 b8 b122 b44 b194
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d10280 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 8 ∨ v 33 ∨ ¬ v 44 ∨ v 41 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b4 : v 4 := u6x2 (d10117 v h) (neg2 b225) b41 b33 b3 b2
  have b42 : ¬ v 42 := u4x2 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b44)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d10281 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 11 ∨ v 273 ∨ v 41 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  exact u4x4 (d7984 v h) b230 b3 b41 b194

theorem d10282 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 225 ∨ ¬ v 8 ∨ ¬ v 34 ∨ ¬ v 44 ∨ v 41 ∨ v 3 ∨ ¬ v 6 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b42 : ¬ v 42 := u4x2 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b44)
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  exact u9x9 (d10215 v h) b42 b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)

end Cached8101.EightSquare
