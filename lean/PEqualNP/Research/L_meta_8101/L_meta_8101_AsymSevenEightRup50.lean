import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup49

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21326 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 94 ∨ v 361 ∨ v 313 ∨ ¬ v 3 ∨ ¬ v 86 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 580 ∨ ¬ v 6 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d21327 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 95 ∨ ¬ v 86 ∨ ¬ v 68 ∨ v 138 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 580 ∨ v 612 ∨ v 81 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b16 : ¬ v 16 := u11x0 (d20901 v h) (neg2 b5) (neg2 b35) (neg2 b95) (neg2 b86) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b85 : ¬ v 85 := u8x2 (d18329 v h) b16 b612 b4 b8 b34 (neg2 b102) (neg2 b58)
  have b88 : ¬ v 88 := u9x0 (d20853 v h) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b313 : ¬ v 313 := u5x0 (d7865 v h) (neg2 b5) (neg2 b78) (neg2 b58) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b94 : v 94 := u15x0 (d21314 v h) b331 b283 b328 b280 b33 b8 (neg2 b3) b333 b285 (neg2 b95) (neg2 b17) b20 b60 (neg2 b18)
  have b14 : ¬ v 14 := u12x0 (d21326 v h) (neg2 b94) b361 b313 (neg2 b3) (neg2 b86) (neg2 b17) (neg2 b102) (neg2 b35) b580 (neg2 b6) b579
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b217 : v 217 := u5x1 (d18867 v h) b218 b219 (neg2 b78) b8
  have b10 : v 10 := u5x2 (d18782 v h) b252 b81 b254 b253
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  exact u8x8 (d17745 v h) b33 (neg2 b87) b328 b280 b25 (neg2 b95) b1 (neg2 b58)

theorem d21328 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b173 : ¬ v 173 := u9x0 (d21324 v h) (neg2 b5) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b95 : v 95 := u9x0 (d21325 v h) (neg2 b5) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b3 : ¬ v 3 := u17x0 (d21327 v h) (neg2 b95) (neg2 b86) (neg2 b68) b138 (neg2 b17) (neg2 b5) (neg2 b102) (neg2 b35) (neg2 b29) b580 b612 b81 (neg2 b6) b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b85 : ¬ v 85 := u12x2 (d21318 v h) b8 b3 b59 b4 (neg2 b5) b34 (neg2 b102) b612 (neg2 b6) (neg2 b58) b60
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d21329 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 179 ∨ v 59 ∨ ¬ v 68 ∨ v 5 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b177 : ¬ v 177 := u7x0 (d21303 v h) b59 b5 b17 b20 b60 (neg2 b18)
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u7x7 (d20936 v h) b23 b17 (neg2 b93) b576 b444 (neg2 b58) b443

theorem d21330 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 92 ∨ ¬ v 34 ∨ v 223 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 8 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b222 : v 222 := u8x4 (d19565 v h) b223 b217 b8 b20 (neg2 b17) b218 (neg2 b3)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u9x9 (d19651 v h) b310 (neg2 b92) b544 (neg2 b85) b12 b355 b307 b543 b358

theorem d21331 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 592 ∨ v 39 ∨ v 33 ∨ v 325 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 612 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b327 : v 327 := u6x2 (d18813 v h) b325 (neg2 b323) b33 b328 (neg2 b88)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  exact u4x4 (d10231 v h) b311 (neg2 b97) b592 b591

theorem d21332 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 5 ∨ v 8 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  exact u6x6 (d19530 v h) b94 b8 (neg2 b3) b20 b87 (neg2 b17)

theorem d21333 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 78 ∨ ¬ v 34 ∨ ¬ v 173 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 88 ∨ v 59 ∨ v 5 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 35 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b85 : ¬ v 85 := u11x0 (d21330 v h) (neg2 b92) (neg2 b34) b223 (neg2 b3) (neg2 b17) (neg2 b102) b8 b20 b60 (neg2 b18)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b27 : v 27 := u10x0 (d21332 v h) (neg2 b138) (neg2 b173) (neg2 b3) (neg2 b17) b5 b8 b20 (neg2 b58) (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u9x2 (d21331 v h) (neg2 b323) b592 b33 b325 (neg2 b88) (neg2 b102) b612 b591
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d21334 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 34 ∨ ¬ v 173 ∨ ¬ v 3 ∨ v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u17x0 (d21333 v h) b78 (neg2 b34) (neg2 b173) b33 (neg2 b3) (neg2 b17) (neg2 b88) b59 b5 (neg2 b102) b8 (neg2 b35) (neg2 b508) b20 b60 (neg2 b18)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b92 : ¬ v 92 := u11x1 (d21330 v h) (neg2 b85) (neg2 b34) b223 (neg2 b3) (neg2 b17) (neg2 b102) b8 b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u12x8 (d21021 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) b444 (neg2 b58) b443
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b41 : ¬ v 41 := u7x0 (d19172 v h) (neg2 b22) (neg2 b18) b163 (neg2 b17) b78 b164
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b317 : ¬ v 317 := u5x1 (d18856 v h) b319 b40 b321 (neg2 b88)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b27 : v 27 := u9x5 (d19763 v h) (neg2 b87) b339 (neg2 b58) b5 b443 (neg2 b101) b444 b291
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d21335 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 331 ∨ v 283 ∨ ¬ v 34 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b27 : v 27 := u10x0 (d21332 v h) (neg2 b138) (neg2 b173) (neg2 b3) (neg2 b17) b5 b8 b20 (neg2 b58) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b87 : ¬ v 87 := u10x0 (d20855 v h) b334 b286 b26 b333 b285 b331 b283 b411 b60
  exact u6x6 (d19530 v h) b94 b8 (neg2 b3) b20 b87 (neg2 b17)

theorem d21336 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 78 ∨ ¬ v 34 ∨ ¬ v 93 ∨ ¬ v 3 ∨ v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b10 : ¬ v 10 := u12x8 (d21021 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) b444 (neg2 b58) b443
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b86 : ¬ v 86 := u2x1 h.g14.c1228 (neg2 b257)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b14 : ¬ v 14 := u4x2 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b16)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  exact u9x9 (d18763 v h) (neg2 b88) b39 b576 b316 b361 b364 b575 b313 (neg2 b93)

theorem d21337 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 136 ∨ ¬ v 17 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d21338 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 313 ∨ v 361 ∨ ¬ v 93 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 576 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d18763 v h) (neg2 b88) b39 b576 b316 b361 b364 b575 b313 (neg2 b93)

theorem d21339 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 173 ∨ ¬ v 3 ∨ v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b78 : v 78 := u12x0 (d21334 v h) (neg2 b34) (neg2 b173) (neg2 b3) b95 (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b138 : ¬ v 138 := u13x0 (d21335 v h) b331 b283 (neg2 b34) (neg2 b173) (neg2 b3) (neg2 b17) b5 (neg2 b35) (neg2 b6) b20 b60 (neg2 b18)
  have b85 : ¬ v 85 := u13x0 (d21336 v h) (neg2 b78) (neg2 b34) (neg2 b93) (neg2 b3) b95 (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u9x9 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547

theorem d21340 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 34 ∨ ¬ v 173 ∨ v 33 ∨ v 19 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 59 ∨ v 5 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 29 ∨ v 612 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b414 : ¬ v 414 := u16x0 (d13700 v h) b443 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b572 b444 b576 b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b27 : v 27 := u10x0 (d21332 v h) (neg2 b138) (neg2 b173) (neg2 b3) (neg2 b17) b5 b8 b20 (neg2 b58) (neg2 b18)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d21342 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 339 ∨ v 291 ∨ ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 289 ∨ v 337 ∨ v 8 ∨ v 20 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u9x0 (d18757 v h) b339 b289 b444 b291 b27 b337 (neg2 b101) b443
  exact u6x6 (d19530 v h) b94 b8 (neg2 b3) b20 b87 (neg2 b17)

theorem d21343 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 3 ∨ v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b34 : ¬ v 34 := u11x0 (d21339 v h) (neg2 b173) (neg2 b3) b95 (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b138 : ¬ v 138 := u17x0 (d21340 v h) b34 (neg2 b173) b33 b19 b4 (neg2 b3) (neg2 b17) b59 b5 (neg2 b102) b8 (neg2 b29) b612 b20 b60 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b27 : v 27 := u11x0 (d21342 v h) b339 b291 (neg2 b173) (neg2 b3) (neg2 b17) b289 b337 b8 b20 b443
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b327 : v 327 := u6x2 (d18813 v h) b325 (neg2 b323) b33 b328 (neg2 b88)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b311 : ¬ v 311 := u6x1 (d10266 v h) b31 b610 b608 (neg2 b101) b607
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  exact u4x4 (d10231 v h) b311 (neg2 b97) b592 b591

theorem d21344 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b173 : ¬ v 173 := u10x0 (d21343 v h) (neg2 b3) b95 (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b27 : v 27 := u8x2 (d20900 v h) b5 (neg2 b94) b19 (neg2 b101) b444 (neg2 b58) b443
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b327 : v 327 := u6x2 (d18813 v h) b325 (neg2 b323) b33 b328 (neg2 b88)
  exact u3x3 h.g19.c1695 (neg2 b327) (neg2 b94) b25

theorem d21345 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 173 ∨ v 3 ∨ ¬ v 68 ∨ v 289 ∨ v 337 ∨ v 159 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b27 : ¬ v 27 := u13x9 (d18445 v h) b3 b154 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 b153 (neg2 b68) (neg2 b6)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u9x0 (d18757 v h) b339 b289 b444 b291 b27 b337 (neg2 b101) b443
  exact u6x6 (d21289 v h) b87 b94 b7 b20 (neg2 b2) (neg2 b18)

theorem d21346 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 19 ∨ ¬ v 39 ∨ ¬ v 138 ∨ ¬ v 173 ∨ v 179 ∨ v 5 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b86 : ¬ v 86 := u10x0 (d18742 v h) b339 b444 b19 b292 b291 b340 b289 b443 b337
  have b7 : v 7 := u6x2 (d21289 v h) b87 b94 b20 (neg2 b2) (neg2 b18)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b13 : ¬ v 13 := u3x1 (d18679 v h) (neg2 b7) (neg2 b39)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d21347 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 3 ∨ v 179 ∨ ¬ v 88 ∨ ¬ v 68 ∨ v 5 ∨ v 159 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b34 : ¬ v 34 := u13x0 (d21345 v h) (neg2 b173) b3 (neg2 b68) b289 b337 b159 (neg2 b35) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c176 (neg2 b4) (neg2 b6) (neg2 b18)
  have b27 : v 27 := u10x0 (d21346 v h) b19 (neg2 b39) (neg2 b138) (neg2 b173) b179 b5 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b153 : v 153 := u8x5 (d18422 v h) b3 b154 b544 b26 (neg2 b27) (neg2 b68) (neg2 b6)
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d21348 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b3 : ¬ v 3 := u9x0 (d21344 v h) b95 (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : ¬ v 173 := u13x0 (d21347 v h) b3 b179 (neg2 b88) (neg2 b68) b5 b159 (neg2 b35) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b101 : v 101 := u6x3 (d20740 v h) (neg2 b34) b212 b222 (neg2 b2) (neg2 b18)
  have b94 : v 94 := u7x1 (d19083 v h) b7 (neg2 b18) b20 (neg2 b2) b212 b222
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b27 : v 27 := u8x2 (d20900 v h) b5 (neg2 b94) b19 (neg2 b101) b444 (neg2 b58) b443
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d21349 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 325 ∨ ¬ v 17 ∨ ¬ v 173 ∨ ¬ v 95 ∨ v 59 ∨ v 5 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b27 : v 27 := u11x0 (d21342 v h) b339 b291 (neg2 b173) (neg2 b3) (neg2 b17) b289 b337 b8 b20 b443
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b90 : v 90 := u5x0 (d18816 v h) (neg2 b323) b325 b328 b327
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b55 : v 55 := u5x0 (d10177 v h) (neg2 b311) (neg2 b90) b564 b563
  have b56 : v 56 := u5x0 (d10182 v h) (neg2 b317) (neg2 b90) b564 b563
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b40 : v 40 := u6x0 (d10222 v h) (neg2 b317) b586 (neg2 b95) b584 b583
  exact u4x4 h.g6.c560 (neg2 b39) (neg2 b40) (neg2 b55) (neg2 b56)

theorem d21350 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 95 ∨ v 59 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b3 : ¬ v 3 := u13x0 (d21349 v h) b325 (neg2 b17) (neg2 b173) (neg2 b95) b59 b5 (neg2 b102) (neg2 b35) (neg2 b508) (neg2 b6) b20 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b34 : ¬ v 34 := u13x0 (d21345 v h) (neg2 b173) b3 (neg2 b68) b289 b337 b159 (neg2 b35) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b85 : ¬ v 85 := u11x7 (d18443 v h) b34 b3 b158 (neg2 b35) b544 (neg2 b508) b159 b78 (neg2 b58) (neg2 b6)
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d21352 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 86 ∨ ¬ v 95 ∨ v 5 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 63 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b179 : v 179 := u8x1 (d21329 v h) b17 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b22 : v 22 := u10x0 (d20743 v h) b24 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  exact u8x8 (d20742 v h) b38 (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548

theorem d21353 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 325 ∨ ¬ v 17 ∨ ¬ v 172 ∨ ¬ v 95 ∨ v 59 ∨ v 5 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b27 : v 27 := u8x2 (d20900 v h) b5 (neg2 b94) b19 (neg2 b101) b444 (neg2 b58) b443
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b90 : v 90 := u5x0 (d18816 v h) (neg2 b323) b325 b328 b327
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b55 : v 55 := u5x0 (d10177 v h) (neg2 b311) (neg2 b90) b564 b563
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  exact u4x4 h.g5.c493 (neg2 b27) (neg2 b31) (neg2 b51) (neg2 b55)

theorem d21354 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b5 : ¬ v 5 := u8x0 (d21328 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b95 : v 95 := u8x0 (d21348 v h) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b173 : ¬ v 173 := u12x0 (d21350 v h) (neg2 b95) b59 (neg2 b68) b5 (neg2 b102) (neg2 b35) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b17 : v 17 := u11x0 (d21352 v h) (neg2 b86) (neg2 b95) b5 (neg2 b102) (neg2 b35) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b3 : ¬ v 3 := u13x0 (d21353 v h) b325 (neg2 b17) (neg2 b172) (neg2 b95) b59 b5 (neg2 b102) (neg2 b35) (neg2 b508) (neg2 b6) b20 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : v 34 := u11x0 (d18443 v h) b3 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b101 : v 101 := u6x3 (d20740 v h) (neg2 b34) b212 b222 (neg2 b2) (neg2 b18)
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b27 : v 27 := u8x2 (d20900 v h) b5 (neg2 b94) b19 (neg2 b101) b444 (neg2 b58) b443
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d21355 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b102 : ¬ v 102 := u7x0 (d21354 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b137 : ¬ v 137 := u5x1 (d5685 v h) (neg2 b88) (neg2 b172) (neg2 b5) (neg2 b2)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b10 : v 10 := u11x6 (d20928 v h) b102 (neg2 b3) b252 b257 (neg2 b6) (neg2 b508) b21 b444 (neg2 b58) (neg2 b18)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u9x9 (d19105 v h) (neg2 b86) (neg2 b101) b27 (neg2 b94) b337 b443 b444 b289 b19

theorem d21356 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 22 ∨ ¬ v 86 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b24 : v 24 := u10x1 (d20743 v h) b22 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d21357 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 325 ∨ ¬ v 17 ∨ v 217 ∨ v 5 ∨ ¬ v 88 ∨ v 222 ∨ ¬ v 94 ∨ v 59 ∨ ¬ v 95 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b27 : v 27 := u8x2 (d20900 v h) b5 (neg2 b94) b19 (neg2 b101) b444 (neg2 b58) b443
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b328 : v 328 := u6x4 (d18813 v h) b325 (neg2 b323) b327 b33 (neg2 b88)
  exact u3x3 h.g19.c1702 (neg2 b328) (neg2 b101) b25

theorem d21358 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b102 : ¬ v 102 := u7x0 (d21354 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b5 : ¬ v 5 := u7x0 (d21355 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b179 : ¬ v 179 := u6x0 (d21356 v h) b22 (neg2 b86) b20 b60 (neg2 b18)
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b3 : ¬ v 3 := u15x0 (d21357 v h) b325 (neg2 b17) b217 b5 (neg2 b88) b222 (neg2 b94) b59 (neg2 b95) (neg2 b35) (neg2 b29) (neg2 b6) b20 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b101 : v 101 := u6x3 (d20740 v h) (neg2 b34) b212 b222 (neg2 b2) (neg2 b18)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b27 : v 27 := u8x2 (d20900 v h) b5 (neg2 b94) b19 (neg2 b101) b444 (neg2 b58) b443
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d21359 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 173 ∨ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : v 59 := u7x2 (d21073 v h) b17 b508 b21 b444 (neg2 b58) b443
  have b177 : v 177 := u7x1 (d21304 v h) (neg2 b173) b5 b17 b20 b60 (neg2 b18)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : ¬ v 84 := u2x1 h.g10.c924 (neg2 b177)
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d21360 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b508 : ¬ v 508 := u6x0 (d21358 v h) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u7x0 (d21359 v h) (neg2 b173) b508 b21 b20 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b81 : v 81 := u6x2 (d21309 v h) b88 b95 b21 b60 (neg2 b18)
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b86 : ¬ v 86 := u2x1 h.g12.c1090 (neg2 b222)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b193 : v 193 := u5x1 (d18907 v h) (neg2 b81) b35 b192 b194
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d21361 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b508 : ¬ v 508 := u6x0 (d21358 v h) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b173 : ¬ v 173 := u7x0 (d21360 v h) (neg2 b102) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b17 : v 17 := u7x0 (d21073 v h) b508 b59 b21 b444 (neg2 b58) b443
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b179 : ¬ v 179 := u6x0 (d21356 v h) b22 (neg2 b86) b20 b60 (neg2 b18)
  have b95 : ¬ v 95 := u10x0 (d18466 v h) b35 (neg2 b137) (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b81 : v 81 := u6x2 (d21309 v h) b88 b95 b21 b60 (neg2 b18)
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b93 : ¬ v 93 := u2x1 h.g12.c1093 (neg2 b223)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b192 : v 192 := u5x3 (d18907 v h) (neg2 b81) b193 b35 b194
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  exact u4x4 h.g1.c111 (neg2 b11) (neg2 b15) (neg2 b38) (neg2 b40)

theorem d21362 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21358 v h) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b102 : ¬ v 102 := u6x0 (d21361 v h) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u3x2 (d11414 v h) (neg2 b243) (neg2 b19)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b17 : v 17 := u7x0 (d21073 v h) b508 b59 b21 b444 (neg2 b58) b443
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b81 : v 81 := u5x1 (d18780 v h) b257 b21 b258 b259
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b27 : v 27 := u12x5 (d18475 v h) (neg2 b101) (neg2 b137) (neg2 b172) b339 b291 b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d21363 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 34 ∨ v 192 ∨ v 35 ∨ ¬ v 173 ∨ v 19 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  have b193 : ¬ v 193 := u11x0 (d21018 v h) (neg2 b34) (neg2 b26) (neg2 b101) b27 b576 b608 b444 (neg2 b58) b443 (neg2 b18)
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d21364 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 27 ∨ v 192 ∨ v 340 ∨ v 292 ∨ v 35 ∨ ¬ v 173 ∨ ¬ v 5 ∨ v 81 ∨ v 6 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b79 : ¬ v 79 := u7x0 (d18764 v h) (neg2 b93) b19 b340 b292 b6 (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  exact u8x8 (d19100 v h) (neg2 b193) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9

theorem d21365 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 88 ∨ v 35 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ v 6 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  exact u9x9 (d18751 v h) (neg2 b88) b35 b443 b444 (neg2 b102) b339 b291 b289 b337

theorem d21366 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b78 : ¬ v 78 := u9x0 (d21365 v h) (neg2 b88) b35 (neg2 b102) b339 b291 b6 b444 b443
  have b34 : v 34 := u5x3 (d18849 v h) b78 b157 b158 b159
  have b27 : v 27 := u11x0 (d21363 v h) (neg2 b34) b192 b35 (neg2 b173) b19 b608 b6 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b152 : ¬ v 152 := u13x0 (d21364 v h) (neg2 b27) b192 b340 b292 b35 (neg2 b173) (neg2 b5) b81 b6 b20 (neg2 b2) (neg2 b18)
  exact u5x5 (d18841 v h) b26 b78 b154 b152 b153

theorem d21367 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 289 ∨ v 337 ∨ v 7 ∨ v 339 ∨ v 291 ∨ ¬ v 173 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u9x0 (d18757 v h) b339 b289 b444 b291 b27 b337 (neg2 b101) b443
  exact u6x6 (d21289 v h) b87 b94 b7 b20 (neg2 b2) (neg2 b18)

theorem d21368 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 4 ∨ ¬ v 35 ∨ ¬ v 102 ∨ ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 68 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b27 : v 27 := u10x0 (d21367 v h) b289 b337 b7 b339 b291 (neg2 b173) b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b87 : ¬ v 87 := u9x1 (d17757 v h) b31 b361 b313 b316 b364 (neg2 b93) b576 b575
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  exact u9x9 (d18432 v h) (neg2 b101) b283 b331 b34 (neg2 b88) b333 b285 b26 b411

theorem d21369 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 23 ∨ ¬ v 13 ∨ ¬ v 173 ∨ v 608 ∨ v 6 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b31 : v 31 := u10x1 (d18055 v h) b23 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d21370 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 94 ∨ v 26 ∨ v 39 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d21371 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b35 : v 35 := u8x0 (d21366 v h) (neg2 b173) (neg2 b5) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b88 : ¬ v 88 := u12x0 (d21368 v h) b4 (neg2 b35) (neg2 b102) (neg2 b173) (neg2 b17) (neg2 b5) (neg2 b68) b6 b20 b60 (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b95 : v 95 := u6x1 (d21309 v h) b88 b81 b21 b60 (neg2 b18)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b27 : v 27 := u9x0 (d21369 v h) b23 (neg2 b13) (neg2 b173) b608 b6 b20 (neg2 b58) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b78 : v 78 := u8x2 (d19602 v h) b26 b92 b34 b159 b154 (neg2 b27) (neg2 b35)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b87 : ¬ v 87 := u9x0 (d17728 v h) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b281 : ¬ v 281 := u8x0 (d21370 v h) (neg2 b94) b26 b39 b34 (neg2 b102) (neg2 b508) b579
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b10 : v 10 := u7x5 (d14989 v h) b281 (neg2 b58) (neg2 b27) b6 (neg2 b29) b60
  have b414 : v 414 := u3x1 (d8262 v h) (neg2 b78) b413
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  exact u6x6 (d10266 v h) b31 (neg2 b311) b610 b608 (neg2 b101) b607

theorem d21372 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u8x0 (d21366 v h) (neg2 b173) (neg2 b5) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b3 : ¬ v 3 := u8x0 (d21371 v h) (neg2 b173) (neg2 b5) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b88 : ¬ v 88 := u2x1 h.g9.c828 (neg2 b157)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u3x3 h.g23.c2063 (neg2 b374) (neg2 b317) b15

theorem d21373 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 289 ∨ v 337 ∨ ¬ v 172 ∨ v 19 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  exact u6x6 (d21309 v h) b88 b95 b81 b21 b60 (neg2 b18)

theorem d21374 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 11 ∨ v 7 ∨ ¬ v 78 ∨ ¬ v 172 ∨ ¬ v 508 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b26 : v 26 := u12x5 (d20608 v h) b27 b7 b20 (neg2 b78) (neg2 b172) (neg2 b2) (neg2 b18) b607 b61 b608 b6
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  exact u11x11 (d18136 v h) b22 b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443

theorem d21375 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 556 ∨ v 38 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 34 ∨ v 612 ∨ v 555 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b558 : v 558 := u6x2 (d10166 v h) (neg2 b281) b34 b556 b555 (neg2 b88)
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  exact u2x2 h.g33.c2858 (neg2 b558) b353

theorem d21376 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 257 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 21 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b247 : v 247 := u7x1 (d21306 v h) b95 b257 b81 b21 b60 (neg2 b18)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b281 : ¬ v 281 := u8x0 (d21375 v h) b556 b38 (neg2 b88) (neg2 b102) b34 b612 b555
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u3x1 (d8262 v h) (neg2 b78) b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b558 : ¬ v 558 := u3x0 h.g33.c2860 (neg2 b329) b34
  have b305 : ¬ v 305 := u5x1 (d10272 v h) b38 b614 b612 (neg2 b102)
  exact u5x5 (d10159 v h) b305 b558 b556 b555 (neg2 b88)

theorem d21377 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 35 ∨ v 307 ∨ v 355 ∨ v 289 ∨ v 337 ∨ ¬ v 86 ∨ ¬ v 5 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b94 : v 94 := u7x1 (d19083 v h) b7 (neg2 b18) b20 (neg2 b2) b212 b222
  have b101 : v 101 := u7x3 (d19084 v h) b7 (neg2 b2) b222 b212 (neg2 b18) b20
  have b27 : v 27 := u9x2 (d19105 v h) (neg2 b86) (neg2 b101) (neg2 b94) b337 b443 b444 b289 b19
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b305 : ¬ v 305 := u5x0 (d18839 v h) b310 b307 (neg2 b94) b30
  have b353 : ¬ v 353 := u5x0 (d18840 v h) b358 b355 b30 (neg2 b94)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d21378 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 38 ∨ ¬ v 35 ∨ v 307 ∨ v 355 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 21 ∨ v 548 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b95 : v 95 := u10x0 (d21376 v h) (neg2 b102) (neg2 b35) (neg2 b78) b257 (neg2 b5) (neg2 b508) b21 b60 (neg2 b18)
  exact u8x8 (d20742 v h) b38 (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548

theorem d21379 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 30 ∨ v 26 ∨ ¬ v 88 ∨ ¬ v 94 ∨ v 556 ∨ v 34 ∨ v 580 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b558 : v 558 := u6x2 (d10166 v h) (neg2 b281) b34 b556 b555 (neg2 b88)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b353 : v 353 := u2x1 h.g33.c2858 (neg2 b558)
  exact u3x3 h.g35.c3120 (neg2 b582) (neg2 b353) b30

theorem d21380 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b173 : ¬ v 173 := u7x0 (d21372 v h) (neg2 b5) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b35 : v 35 := u10x0 (d21373 v h) b289 b337 (neg2 b172) b19 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u11x0 (d21377 v h) (neg2 b35) b307 b355 b289 b337 (neg2 b86) (neg2 b5) b20 b60 (neg2 b18)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b102 : ¬ v 102 := u13x0 (d21378 v h) b38 (neg2 b35) b307 b355 (neg2 b78) (neg2 b86) (neg2 b5) (neg2 b508) b21 b548 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b27 : v 27 := u10x0 (d21374 v h) (neg2 b11) b7 (neg2 b78) (neg2 b172) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b101 : ¬ v 101 := u9x0 (d18432 v h) b283 b331 b34 (neg2 b88) b333 b285 b26 b411
  have b212 : v 212 := u7x4 (d19084 v h) b7 (neg2 b2) b222 b101 (neg2 b18) b20
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b281 : ¬ v 281 := u9x0 (d21379 v h) b30 b26 (neg2 b88) (neg2 b94) b556 b34 b580 (neg2 b58)
  have b10 : v 10 := u7x5 (d14989 v h) b281 (neg2 b58) (neg2 b27) b6 (neg2 b29) b60
  have b8 : v 8 := u7x4 (d19418 v h) b281 b60 b6 (neg2 b378) (neg2 b377) (neg2 b35)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b32 : v 32 := u8x0 (d18583 v h) b319 b367 (neg2 b87) b25 b1 (neg2 b58) (neg2 b94)
  have b16 : v 16 := u13x0 (d18584 v h) (neg2 b87) b33 (neg2 b35) (neg2 b88) (neg2 b95) b25 b1 (neg2 b78) (neg2 b508) (neg2 b58) (neg2 b94) (neg2 b27)
  exact u4x4 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29) (neg2 b32)

theorem d21381 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 88 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 35 ∨ v 289 ∨ v 337 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u9x9 (d18751 v h) (neg2 b88) b35 b443 b444 (neg2 b102) b339 b291 b289 b337

theorem d21382 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 27 ∨ ¬ v 173 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u9x9 (d21369 v h) b27 b23 (neg2 b13) (neg2 b173) b608 b6 b20 (neg2 b58) (neg2 b2)

theorem d21383 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 78 ∨ ¬ v 88 ∨ ¬ v 173 ∨ ¬ v 102 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b34 : v 34 := u5x3 (d18849 v h) b78 b157 b158 b159
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b26 : v 26 := u7x2 (d21078 v h) b6 b27 b608 b444 b136 b443
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  have b13 : ¬ v 13 := u8x0 (d21382 v h) b27 (neg2 b173) b608 b6 b20 b60 (neg2 b18)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  exact u4x4 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d21384 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 19 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 173 ∨ ¬ v 102 ∨ v 5 ∨ v 59 ∨ ¬ v 29 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : v 34 := u5x3 (d18849 v h) b78 b157 b158 b159
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b27 : v 27 := u10x0 (d21383 v h) b78 (neg2 b88) (neg2 b173) (neg2 b102) b608 b6 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b327 : v 327 := u6x2 (d18813 v h) b325 (neg2 b323) b33 b328 (neg2 b88)
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  exact u3x3 h.g19.c1695 (neg2 b327) (neg2 b94) b25

theorem d21385 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 307 ∨ v 355 ∨ ¬ v 78 ∨ ¬ v 173 ∨ v 61 ∨ v 5 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b26 : v 26 := u8x3 (d20625 v h) b27 (neg2 b101) (neg2 b78) b607 b61 b608 b6
  have b13 : ¬ v 13 := u8x0 (d21382 v h) b27 (neg2 b173) b608 b6 b20 b60 (neg2 b18)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  exact u9x9 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547

theorem d21386 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 35 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b19 : v 19 := u9x0 (d21381 v h) (neg2 b88) (neg2 b93) (neg2 b102) b35 b289 b337 b444 b443
  have b78 : v 78 := u14x0 (d21384 v h) (neg2 b19) (neg2 b17) (neg2 b88) (neg2 b173) (neg2 b102) b5 b59 (neg2 b29) b608 b6 b20 b60 (neg2 b18)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u9x1 (d20943 v h) b4 b6 b544 b444 b543 b411 b443 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b27 : v 27 := u12x0 (d21385 v h) b307 b355 (neg2 b78) (neg2 b173) b61 b5 b608 b6 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b375 : v 375 := u6x1 (d4432 v h) (neg2 b58) b608 b25 b610 (neg2 b101)
  have b414 : v 414 := u6x3 (d4425 v h) (neg2 b78) b26 b608 b610 (neg2 b101)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b614 : ¬ v 614 := u5x0 (d16185 v h) (neg2 b323) (neg2 b17) (neg2 b329) (neg2 b18)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d21389 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 27 ∨ v 193 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 35 ∨ v 5 ∨ v 59 ∨ ¬ v 68 ∨ v 580 ∨ v 612 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b179 : v 179 := u8x1 (d21329 v h) b17 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b22 : v 22 := u6x1 (d21356 v h) (neg2 b179) (neg2 b86) b20 b60 (neg2 b18)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b208 : v 208 := u4x1 (d18798 v h) (neg2 b100) b20 b207
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c362 (neg2 b22) (neg2 b23) (neg2 b38)
  have b33 : v 33 := u12x5 (d20203 v h) b39 b580 b35 b13 (neg2 b102) (neg2 b94) b59 b27 b612 (neg2 b58) b444
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b184 : v 184 := u5x2 (d18893 v h) (neg2 b78) b183 b6 b182
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  exact u5x5 (d18903 v h) b189 b187 b79 b27 b188

theorem d21390 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 38 ∨ ¬ v 17 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 217 ∨ ¬ v 172 ∨ ¬ v 102 ∨ v 61 ∨ v 35 ∨ v 5 ∨ v 59 ∨ v 580 ∨ v 608 ∨ v 612 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b101 : ¬ v 101 := u6x3 (d20635 v h) b26 b608 b27 b444 b6
  have b7 : v 7 := u12x1 (d20608 v h) b27 b20 (neg2 b78) (neg2 b172) b26 (neg2 b2) (neg2 b18) b607 b61 b608 b6
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b11 : ¬ v 11 := u3x1 (d18717 v h) (neg2 b7) (neg2 b38)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b39 : v 39 := u12x0 (d20203 v h) b580 b35 b13 (neg2 b102) b33 (neg2 b94) b59 b27 b612 (neg2 b58) b444
  have b22 : v 22 := u6x1 (d21356 v h) (neg2 b179) (neg2 b86) b20 b60 (neg2 b18)
  exact u4x4 h.g4.c362 (neg2 b22) (neg2 b23) (neg2 b38) (neg2 b39)

theorem d21391 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 26 ∨ v 27 ∨ v 247 ∨ v 222 ∨ v 608 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d21392 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 178 ∨ ¬ v 38 ∨ v 87 ∨ v 5 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b7 : v 7 := u6x2 (d21289 v h) b87 b94 b20 (neg2 b2) (neg2 b18)
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b11 : ¬ v 11 := u3x1 (d18717 v h) (neg2 b7) (neg2 b38)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  exact u5x5 (d18902 v h) b178 b179 (neg2 b58) b5 b177

theorem d21393 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 101 ∨ ¬ v 94 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  exact u9x9 (d18424 v h) b12 b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547

theorem d21394 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 94 ∨ v 178 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 86 ∨ v 5 ∨ v 580 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b179 : ¬ v 179 := u6x0 (d21356 v h) b22 (neg2 b86) b20 b60 (neg2 b18)
  have b30 : v 30 := u11x1 (d18136 v h) b22 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  exact u2x2 h.g10.c925 (neg2 b177) b11

theorem d21395 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 193 ∨ ¬ v 95 ∨ ¬ v 136 ∨ v 87 ∨ ¬ v 172 ∨ ¬ v 102 ∨ v 61 ∨ v 35 ∨ v 5 ∨ v 59 ∨ ¬ v 68 ∨ v 580 ∨ v 608 ∨ v 612 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b17 : v 17 := u16x0 (d21389 v h) b27 b193 (neg2 b78) (neg2 b86) (neg2 b102) b35 b5 b59 (neg2 b68) b580 b612 b6 b20 b60 (neg2 b18)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b38 : v 38 := u8x0 (d20742 v h) (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548
  have b26 : v 26 := u20x0 (d21390 v h) (neg2 b38) (neg2 b17) b27 (neg2 b3) (neg2 b78) b217 (neg2 b172) (neg2 b102) b61 b35 b5 b59 b580 b608 b612 b6 b20 b60 (neg2 b18)
  have b93 : ¬ v 93 := u9x0 (d21391 v h) (neg2 b26) b27 b247 b222 b608 b20 b60 (neg2 b18)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b94 : v 94 := u8x0 (d21392 v h) b178 (neg2 b38) b87 b5 b20 b60 (neg2 b18)
  have b22 : v 22 := u11x0 (d21394 v h) (neg2 b94) b178 (neg2 b26) b27 (neg2 b86) b5 b580 b20 b60 (neg2 b18)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b101 : ¬ v 101 := u11x1 (d21393 v h) (neg2 b22) (neg2 b94) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b78) (neg2 b86) b548 b547 (neg2 b18)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b184 : v 184 := u5x2 (d18893 v h) (neg2 b78) b183 b6 b182
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d21396 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ v 5 ∨ v 59 ∨ ¬ v 68 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b179 : v 179 := u8x1 (d21329 v h) b17 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b317 : v 317 := u5x0 (d10255 v h) (neg2 b100) b604 b603 b606
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  exact u3x3 h.g26.c2315 (neg2 b445) (neg2 b317) b24

theorem d21397 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b173 : ¬ v 173 := u7x0 (d21386 v h) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b19 : v 19 := u10x4 (d21373 v h) b35 b289 b337 (neg2 b172) (neg2 b508) b21 b444 b60 (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b95 : v 95 := u6x1 (d21309 v h) b88 b81 b21 b60 (neg2 b18)
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b27 : v 27 := u19x0 (d21395 v h) b193 (neg2 b95) (neg2 b136) b87 (neg2 b172) (neg2 b102) b61 b35 b5 b59 (neg2 b68) b580 b608 b612 b6 b20 b60 (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b17 : v 17 := u8x0 (d21396 v h) (neg2 b323) b5 b59 (neg2 b68) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b275 : ¬ v 275 := u7x1 (d19578 v h) b610 b207 b580 b582 b25 b608
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d21398 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 5 ∨ ¬ v 68 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b78 : v 78 := u10x1 (d21383 v h) b27 (neg2 b88) (neg2 b173) (neg2 b102) b608 b6 b20 b60 (neg2 b18)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u9x1 (d20943 v h) b4 b6 b544 b444 b543 b411 b443 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  exact u12x12 (d21385 v h) b27 b307 b355 (neg2 b78) (neg2 b173) b61 b5 b608 b6 b20 b60 (neg2 b18)

theorem d21399 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b173 : ¬ v 173 := u12x0 (d21398 v h) b27 (neg2 b17) (neg2 b88) (neg2 b102) b5 (neg2 b68) b608 b6 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b247 : v 247 := u7x1 (d21306 v h) b95 b257 b81 b21 b60 (neg2 b18)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b7 : v 7 := u10x2 (d21374 v h) b27 (neg2 b11) (neg2 b78) (neg2 b172) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b38 : ¬ v 38 := u3x2 (d18717 v h) (neg2 b7) (neg2 b11)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b93 : ¬ v 93 := u9x7 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 b547
  have b281 : ¬ v 281 := u8x0 (d21375 v h) b556 b38 (neg2 b88) (neg2 b102) b34 b612 b555
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b8 : v 8 := u7x4 (d19418 v h) b281 b60 b6 (neg2 b378) (neg2 b377) (neg2 b35)
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  exact u2x2 h.g10.c939 (neg2 b182) b12

theorem d21400 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 154 ∨ v 158 ∨ v 153 ∨ v 556 ∨ ¬ v 323 ∨ ¬ v 27 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 612 ∨ v 555 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b34 : v 34 := u5x3 (d18849 v h) b78 b157 b158 b159
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b305 : v 305 := u5x0 (d10159 v h) b558 b556 b555 (neg2 b88)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d21401 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 78 ∨ v 556 ∨ v 184 ∨ v 179 ∨ ¬ v 88 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 5 ∨ v 612 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b183 : v 183 := u5x1 (d18893 v h) (neg2 b78) b184 b6 b182
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b39)
  have b8 : ¬ v 8 := u3x2 (d18678 v h) (neg2 b39) (neg2 b14)
  have b281 : ¬ v 281 := u8x0 (d21375 v h) b556 b38 (neg2 b88) (neg2 b102) b34 b612 b555
  exact u7x7 (d19418 v h) b281 b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)

theorem d21402 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 556 ∨ v 544 ∨ ¬ v 323 ∨ ¬ v 27 ∨ ¬ v 17 ∨ v 184 ∨ v 179 ∨ ¬ v 88 ∨ v 248 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 68 ∨ v 612 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : v 78 := u14x0 (d21400 v h) b154 b158 b153 b556 (neg2 b323) (neg2 b27) (neg2 b17) (neg2 b88) (neg2 b102) (neg2 b35) b612 b555 (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u9x1 (d20943 v h) b4 b6 b544 b444 b543 b411 b443 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b87 : ¬ v 87 := u8x1 (d18050 v h) b31 b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b86 : v 86 := u16x0 (d21401 v h) (neg2 b11) (neg2 b39) (neg2 b78) b556 b184 b179 (neg2 b88) (neg2 b102) (neg2 b35) b5 b612 b6 (neg2 b58) (neg2 b2) b60
  have b23 : v 23 := u9x1 (d18032 v h) (neg2 b86) b364 b316 b361 b313 b576 (neg2 b93) b575
  have b33 : ¬ v 33 := u4x2 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g4.c364 (neg2 b23) (neg2 b24) (neg2 b39)
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b317 : ¬ v 317 := u6x1 (d10162 v h) b40 b558 b556 b555 (neg2 b88)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d21403 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 24 ∨ v 313 ∨ v 361 ∨ ¬ v 86 ∨ v 556 ∨ ¬ v 323 ∨ ¬ v 27 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 612 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b23 : v 23 := u9x1 (d18032 v h) (neg2 b86) b364 b316 b361 b313 b576 (neg2 b93) b575
  have b33 : ¬ v 33 := u4x2 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b39)
  have b40 : ¬ v 40 := u4x3 h.g4.c364 (neg2 b23) (neg2 b24) (neg2 b39)
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b317 : ¬ v 317 := u6x1 (d10162 v h) b40 b558 b556 b555 (neg2 b88)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d21404 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 214 ∨ v 212 ∨ ¬ v 136 ∨ v 592 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 612 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b213 : v 213 := u5x3 (d18735 v h) (neg2 b136) b7 b214 b212
  have b39 : v 39 := u9x2 (d21331 v h) (neg2 b323) b592 b33 b325 (neg2 b88) (neg2 b102) b612 b591
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d21405 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 101 ∨ ¬ v 12 ∨ v 16 ∨ ¬ v 11 ∨ ¬ v 3 ∨ v 87 ∨ ¬ v 323 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 580 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b10 : v 10 := u7x5 (d14989 v h) b281 (neg2 b58) (neg2 b27) b6 (neg2 b29) b60
  have b8 : v 8 := u7x4 (d19418 v h) b281 b60 b6 (neg2 b378) (neg2 b377) (neg2 b35)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b56 : v 56 := u2x1 h.g26.c2273 (neg2 b442)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b32 : ¬ v 32 := u4x1 h.g5.c494 (neg2 b27) (neg2 b51) (neg2 b56)
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  exact u6x6 (d10210 v h) b32 (neg2 b317) b582 b579 (neg2 b94) b580

theorem d21406 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 34 ∨ ¬ v 12 ∨ ¬ v 3 ∨ v 556 ∨ ¬ v 323 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 612 ∨ v 555 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b38 : v 38 := u8x2 (d21375 v h) (neg2 b281) b556 (neg2 b88) (neg2 b102) b34 b612 b555
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d21407 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b27 : v 27 := u8x0 (d21399 v h) b95 (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b173 : ¬ v 173 := u19x0 (d21402 v h) b556 b544 (neg2 b323) (neg2 b27) (neg2 b17) b184 b179 (neg2 b88) b248 (neg2 b102) (neg2 b35) b5 (neg2 b68) b612 b6 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b247 : v 247 := u7x1 (d21306 v h) b95 b257 b81 b21 b60 (neg2 b18)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b93 : ¬ v 93 := u15x0 (d21403 v h) (neg2 b24) b313 b361 (neg2 b86) b556 (neg2 b323) (neg2 b27) (neg2 b17) (neg2 b88) (neg2 b102) (neg2 b35) b612 b20 (neg2 b58)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b34 : ¬ v 34 := u12x0 (d21404 v h) b214 b212 (neg2 b136) b592 (neg2 b323) (neg2 b17) (neg2 b88) (neg2 b102) b612 b60 (neg2 b18)
  have b281 : ¬ v 281 := u10x0 (d21406 v h) b34 (neg2 b12) (neg2 b3) b556 (neg2 b323) (neg2 b88) (neg2 b102) b612 b555
  have b8 : v 8 := u7x4 (d19418 v h) b281 b60 b6 (neg2 b378) (neg2 b377) (neg2 b35)
  have b101 : ¬ v 101 := u17x1 (d21405 v h) b281 (neg2 b12) b16 (neg2 b11) (neg2 b3) b87 (neg2 b323) (neg2 b27) (neg2 b35) (neg2 b29) b580 b608 b6 b20 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  exact u7x7 (d19084 v h) b7 (neg2 b2) b222 b101 b212 (neg2 b18) b20

theorem d21408 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b95 : v 95 := u7x0 (d21407 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b177 : ¬ v 177 := u7x0 (d21303 v h) b59 b5 b17 b20 b60 (neg2 b18)
  have b86 : ¬ v 86 := u11x1 (d21352 v h) b17 (neg2 b95) b5 (neg2 b102) (neg2 b35) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b173 : ¬ v 173 := u7x0 (d21304 v h) b177 b5 b17 b20 b60 (neg2 b18)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u2x2 (d18831 v h) b172 b173

theorem d21409 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 27 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 5 ∨ ¬ v 68 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b13 : ¬ v 13 := u8x0 (d21382 v h) b27 (neg2 b173) b608 b6 b20 b60 (neg2 b18)
  have b88 : ¬ v 88 := u12x3 (d21398 v h) (neg2 b173) b27 (neg2 b17) (neg2 b102) b5 (neg2 b68) b608 b6 b20 b60 (neg2 b18)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b222 : v 222 := u9x4 (d21391 v h) (neg2 b93) (neg2 b26) b27 b247 b608 b20 b60 (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  exact u2x2 h.g12.c1090 (neg2 b222) (neg2 b86)

theorem d21410 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 247 ∨ ¬ v 38 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 87 ∨ ¬ v 86 ∨ v 27 ∨ ¬ v 17 ∨ v 5 ∨ v 580 ∨ v 608 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b93 : ¬ v 93 := u9x0 (d21391 v h) (neg2 b26) b27 b247 b222 b608 b20 b60 (neg2 b18)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b94 : v 94 := u8x0 (d21392 v h) b178 (neg2 b38) b87 b5 b20 b60 (neg2 b18)
  have b22 : v 22 := u11x0 (d21394 v h) (neg2 b94) b178 (neg2 b26) b27 (neg2 b86) b5 b580 b20 b60 (neg2 b18)
  exact u11x11 (d21393 v h) (neg2 b22) (neg2 b101) (neg2 b94) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b78) (neg2 b86) b548 b547 (neg2 b18)

theorem d21411 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 38 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 217 ∨ v 212 ∨ v 222 ∨ ¬ v 17 ∨ v 5 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b11 : ¬ v 11 := u3x1 (d18717 v h) (neg2 b7) (neg2 b38)
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b184 : v 184 := u5x2 (d18893 v h) (neg2 b78) b183 b6 b182
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d21412 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 102 ∨ v 5 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b173 : ¬ v 173 := u11x0 (d21409 v h) b27 (neg2 b17) (neg2 b102) b5 (neg2 b68) b608 b6 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b38 : v 38 := u8x0 (d20742 v h) (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548
  have b101 : v 101 := u13x0 (d21411 v h) (neg2 b38) (neg2 b3) (neg2 b78) b217 b212 b222 (neg2 b17) b5 b6 b20 b60 (neg2 b18)
  have b247 : v 247 := u16x1 (d21410 v h) (neg2 b101) (neg2 b38) (neg2 b3) (neg2 b78) b87 (neg2 b86) b27 (neg2 b17) b5 b580 b608 b6 b20 b60 (neg2 b18)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b7 : v 7 := u10x2 (d21374 v h) b27 (neg2 b11) (neg2 b78) (neg2 b172) (neg2 b508) b6 b20 b60 (neg2 b18)
  exact u3x3 (d18717 v h) (neg2 b7) (neg2 b11) (neg2 b38)

theorem d21413 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 93 ∨ ¬ v 323 ∨ ¬ v 17 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b3 : ¬ v 3 := u4x0 h.g2.c169 (neg2 b4) (neg2 b17) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b311 : ¬ v 311 := u3x1 h.g24.c2188 (neg2 b413) b14
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d21414 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 14 ∨ v 313 ∨ v 307 ∨ v 361 ∨ v 355 ∨ v 283 ∨ ¬ v 13 ∨ ¬ v 93 ∨ v 564 ∨ v 560 ∨ ¬ v 95 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 6 ∨ v 576 ∨ v 563 ∨ v 559 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 377 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u5x0 (d18889 v h) b358 b355 (neg2 b95) b38
  have b305 : ¬ v 305 := u5x0 (d18924 v h) b310 b38 b307 (neg2 b95)
  have b89 : ¬ v 89 := u4x1 (d10167 v h) b353 b559 b560
  have b90 : ¬ v 90 := u4x1 (d10175 v h) b305 b564 b563
  have b39 : v 39 := u9x7 (d19620 v h) b90 b89 b576 b313 (neg2 b102) b575 b361 (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b8 : ¬ v 8 := u3x2 (d18678 v h) (neg2 b39) (neg2 b14)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  exact u5x5 (d18857 v h) (neg2 b281) b89 b283 b285 b286

theorem d21415 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 11 ∨ ¬ v 38 ∨ v 37 ∨ ¬ v 323 ∨ ¬ v 17 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  exact u6x6 (d9495 v h) (neg2 b323) (neg2 b275) b33 b37 b9 (neg2 b379)

theorem d21416 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 285 ∨ v 286 ∨ v 87 ∨ v 358 ∨ v 30 ∨ v 355 ∨ v 283 ∨ ¬ v 3 ∨ v 560 ∨ ¬ v 17 ∨ ¬ v 35 ∨ v 6 ∨ v 20 ∨ v 559 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b89 : v 89 := u5x1 (d18857 v h) (neg2 b281) b283 b285 b286
  have b353 : ¬ v 353 := u5x0 (d18840 v h) b358 b355 b30 (neg2 b94)
  exact u4x4 (d10167 v h) b353 (neg2 b89) b559 b560

theorem d21417 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 87 ∨ v 358 ∨ v 30 ∨ ¬ v 38 ∨ ¬ v 14 ∨ v 355 ∨ v 283 ∨ ¬ v 3 ∨ ¬ v 13 ∨ v 560 ∨ v 37 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 59 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b34 : ¬ v 34 := u9x0 (d21415 v h) b11 (neg2 b38) b37 (neg2 b323) (neg2 b17) b59 b60 (neg2 b18)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b8 : v 8 := u18x0 (d21416 v h) b285 b286 b87 b358 b30 b355 b283 (neg2 b3) b560 (neg2 b17) (neg2 b35) b6 b20 b559 (neg2 b378) (neg2 b377) b60
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  have b275 : ¬ v 275 := u6x1 (d9495 v h) (neg2 b323) b33 b37 b9 (neg2 b379)
  exact u7x7 (d20506 v h) b275 b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59

theorem d21418 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 310 ∨ v 358 ∨ ¬ v 38 ∨ v 313 ∨ v 307 ∨ v 361 ∨ v 355 ∨ ¬ v 13 ∨ ¬ v 93 ∨ v 564 ∨ v 560 ∨ ¬ v 102 ∨ v 576 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b38)
  have b353 : ¬ v 353 := u5x0 (d18879 v h) b358 b22 b355 (neg2 b93)
  have b305 : ¬ v 305 := u5x0 (d18878 v h) b310 b22 b307 (neg2 b93)
  have b89 : ¬ v 89 := u4x1 (d10167 v h) b353 b559 b560
  have b90 : ¬ v 90 := u4x1 (d10175 v h) b305 b564 b563
  exact u9x9 (d19620 v h) b90 b89 b576 b313 (neg2 b102) b575 b361 b39 (neg2 b93)

theorem d21419 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 313 ∨ v 307 ∨ v 361 ∨ v 355 ∨ v 331 ∨ v 283 ∨ ¬ v 3 ∨ ¬ v 13 ∨ ¬ v 173 ∨ v 564 ∨ v 560 ∨ v 37 ∨ ¬ v 323 ∨ ¬ v 27 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 59 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b38 : v 38 := u23x0 (d21414 v h) (neg2 b14) b313 b307 b361 b355 b283 (neg2 b13) (neg2 b93) b564 b560 (neg2 b95) (neg2 b102) (neg2 b35) b6 b576 b563 b559 (neg2 b378) b575 (neg2 b377) (neg2 b2) b60
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b11 : ¬ v 11 := u16x0 (d21418 v h) b310 b358 (neg2 b38) b313 b307 b361 b355 (neg2 b13) (neg2 b93) b564 b560 (neg2 b102) b576 b60 (neg2 b18)
  have b34 : ¬ v 34 := u9x0 (d21415 v h) b11 (neg2 b38) b37 (neg2 b323) (neg2 b17) b59 b60 (neg2 b18)
  have b87 : v 87 := u22x1 (d21417 v h) b11 b358 b30 (neg2 b38) (neg2 b14) b355 b283 (neg2 b3) (neg2 b13) b560 b37 (neg2 b323) (neg2 b17) (neg2 b95) (neg2 b102) (neg2 b35) b59 b6 b20 b60 (neg2 b18)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b31 : v 31 := u7x2 (d18740 v h) (neg2 b87) b313 b583 b361 (neg2 b95) (neg2 b101)
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d21420 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b95 : v 95 := u7x0 (d21407 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b17 : v 17 := u7x0 (d21408 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b27 : v 27 := u11x0 (d21412 v h) (neg2 b17) (neg2 b95) (neg2 b102) b5 (neg2 b68) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b4 : ¬ v 4 := u9x0 (d21413 v h) (neg2 b13) (neg2 b93) (neg2 b323) (neg2 b17) b6 b20 b60 (neg2 b18)
  have b85 : ¬ v 85 := u9x1 (d20943 v h) b4 b6 b544 b444 b543 b411 b443 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b14 : ¬ v 14 := u24x0 (d21419 v h) b313 b307 b361 b355 b331 b283 (neg2 b3) (neg2 b13) (neg2 b173) b564 b560 b37 (neg2 b323) (neg2 b27) (neg2 b17) (neg2 b95) (neg2 b102) (neg2 b35) b59 b6 b20 b60 (neg2 b18)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b10 : v 10 := u5x2 (d18782 v h) b252 b81 b254 b253
  have b86 : v 86 := u2x1 h.g10.c937 (neg2 b182)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  exact u9x9 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547

theorem d21421 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b95 : v 95 := u7x0 (d21407 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b17 : v 17 := u7x0 (d21408 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b27 : v 27 := u11x0 (d21412 v h) (neg2 b17) (neg2 b95) (neg2 b102) b5 (neg2 b68) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b88 : v 88 := u8x0 (d21420 v h) (neg2 b173) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b248 : v 248 := u19x9 (d21402 v h) (neg2 b173) b556 b544 (neg2 b323) (neg2 b27) (neg2 b17) b184 b179 (neg2 b88) (neg2 b102) (neg2 b35) b5 (neg2 b68) b612 b6 b20 b60 (neg2 b18)
  have b78 : v 78 := u14x0 (d21400 v h) b154 b158 b153 b556 (neg2 b323) (neg2 b27) (neg2 b17) (neg2 b88) (neg2 b102) (neg2 b35) b612 b555 (neg2 b18)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b4 : ¬ v 4 := u9x0 (d21413 v h) (neg2 b13) (neg2 b93) (neg2 b323) (neg2 b17) b6 b20 b60 (neg2 b18)
  have b85 : ¬ v 85 := u9x1 (d20943 v h) b4 b6 b544 b444 b543 b411 b443 b60
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b14 : ¬ v 14 := u24x0 (d21419 v h) b313 b307 b361 b355 b331 b283 (neg2 b3) (neg2 b13) (neg2 b173) b564 b560 b37 (neg2 b323) (neg2 b27) (neg2 b17) (neg2 b95) (neg2 b102) (neg2 b35) b59 b6 b20 b60 (neg2 b18)
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b86 : v 86 := u2x1 h.g10.c937 (neg2 b182)
  exact u9x9 (d18032 v h) (neg2 b86) b23 b364 b316 b361 b313 b576 (neg2 b93) b575

theorem d21422 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 310 ∨ v 358 ∨ v 307 ∨ v 355 ∨ ¬ v 86 ∨ v 584 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 95 ∨ ¬ v 102 ∨ v 612 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b38 : v 38 := u8x0 (d20742 v h) (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b22 : v 22 := u9x0 (d18044 v h) (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b33 : ¬ v 33 := u4x2 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b38)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u6x6 (d10222 v h) b40 (neg2 b317) b586 (neg2 b95) b584 b583

theorem d21423 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b95 : v 95 := u7x0 (d21407 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b17 : v 17 := u7x0 (d21408 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b27 : v 27 := u11x0 (d21412 v h) (neg2 b17) (neg2 b95) (neg2 b102) b5 (neg2 b68) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b173 : ¬ v 173 := u7x0 (d21421 v h) (neg2 b102) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b38 : v 38 := u8x0 (d20742 v h) (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b101 : v 101 := u13x0 (d21411 v h) (neg2 b38) (neg2 b3) (neg2 b78) b217 b212 b222 (neg2 b17) b5 b6 b20 b60 (neg2 b18)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b93 : ¬ v 93 := u14x0 (d21422 v h) b310 b358 b307 b355 (neg2 b86) b584 (neg2 b323) (neg2 b17) (neg2 b95) (neg2 b102) b612 b20 (neg2 b58)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b94 : v 94 := u8x0 (d21392 v h) b178 (neg2 b38) b87 b5 b20 b60 (neg2 b18)
  have b305 : ¬ v 305 := u5x0 (d18839 v h) b310 b307 (neg2 b94) b30
  have b353 : ¬ v 353 := u5x0 (d18840 v h) b358 b355 b30 (neg2 b94)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d21424 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 17 ∨ v 22 ∨ ¬ v 3 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  exact u10x10 (d20743 v h) b22 b24 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443

theorem d21425 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 94 ∨ v 178 ∨ ¬ v 172 ∨ v 5 ∨ ¬ v 508 ∨ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b7 : v 7 := u10x2 (d21374 v h) b27 (neg2 b11) (neg2 b78) (neg2 b172) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u11x3 (d21394 v h) b22 (neg2 b94) b178 b27 (neg2 b86) b5 b580 b20 b60 (neg2 b18)
  have b8 : ¬ v 8 := u4x2 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b12)
  have b101 : ¬ v 101 := u6x3 (d20635 v h) b26 b608 b27 b444 b6
  exact u7x7 (d20207 v h) b101 b217 b222 b20 (neg2 b17) b8 (neg2 b3)

theorem d21426 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 584 ∨ v 556 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 23 ∨ ¬ v 95 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b311 : ¬ v 311 := u6x1 (d10165 v h) b39 b558 b556 b555 (neg2 b88)
  exact u5x5 (d10215 v h) b311 b586 (neg2 b95) b584 b583

theorem d21427 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 333 ∨ v 285 ∨ v 34 ∨ ¬ v 323 ∨ v 283 ∨ v 331 ∨ ¬ v 17 ∨ ¬ v 88 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 94 ∨ v 580 ∨ v 608 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b26 : v 26 := u9x7 (d18432 v h) (neg2 b101) b283 b331 b34 (neg2 b88) b333 b285 b411
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d21428 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b5 : ¬ v 5 := u6x0 (d21380 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b35 : v 35 := u6x0 (d21397 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b102 : ¬ v 102 := u6x0 (d21423 v h) (neg2 b508) b21 b20 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b179 : ¬ v 179 := u6x0 (d21356 v h) b22 (neg2 b86) b20 b60 (neg2 b18)
  have b17 : v 17 := u8x0 (d21329 v h) b179 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b184 : ¬ v 184 := u7x0 (d21424 v h) (neg2 b17) b22 (neg2 b3) (neg2 b86) b20 (neg2 b58)
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b27 : v 27 := u15x0 (d21425 v h) (neg2 b12) (neg2 b17) (neg2 b11) (neg2 b3) (neg2 b78) (neg2 b94) b178 (neg2 b172) b5 (neg2 b508) b6 b20 b60 (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b64 : ¬ v 64 := u4x0 (d19861 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b34 : ¬ v 34 := u10x0 (d21426 v h) b584 b556 (neg2 b323) (neg2 b17) (neg2 b88) (neg2 b23) (neg2 b95) (neg2 b58) (neg2 b18)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b101 : ¬ v 101 := u16x0 (d21427 v h) b333 b285 b34 (neg2 b323) b283 b331 (neg2 b17) (neg2 b88) (neg2 b11) (neg2 b23) (neg2 b94) b580 b608 b60 (neg2 b18)
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d21429 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b508 : ¬ v 508 := u5x0 (d21428 v h) b21 b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : v 59 := u7x2 (d21073 v h) b17 b508 b21 b444 (neg2 b58) b443
  have b173 : ¬ v 173 := u7x1 (d21359 v h) b17 b508 b21 b20 b60 (neg2 b18)
  exact u2x2 (d11802 v h) b173 (neg2 b59)

theorem d21430 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 95 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b17 : v 17 := u5x0 (d21429 v h) b21 b20 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u5x0 (d21428 v h) b21 b20 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b608 : v 608 := u11x6 (d21409 v h) (neg2 b173) b27 (neg2 b17) (neg2 b102) b5 (neg2 b68) b6 b20 b60 (neg2 b18)
  have b29 : v 29 := u4x3 (d15156 v h) (neg2 b173) b27 b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b37 : ¬ v 37 := u3x1 (d18722 v h) (neg2 b28) (neg2 b29)
  have b40 : ¬ v 40 := u3x2 (d18723 v h) (neg2 b28) (neg2 b32)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b88 : ¬ v 88 := u10x0 (d18752 v h) b301 b349 b507 b303 b351 b352 b304 b508 b37
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  exact u6x6 (d21309 v h) b88 b95 b81 b21 b60 (neg2 b18)

theorem d21431 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 27 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b17 : v 17 := u5x0 (d21429 v h) b21 b20 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u5x0 (d21428 v h) b21 b20 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b173 : ¬ v 173 := u7x0 (d21430 v h) b95 b27 b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b81 : v 81 := u6x2 (d21309 v h) b88 b95 b21 b60 (neg2 b18)
  exact u5x5 (d9041 v h) (neg2 b81) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)

theorem d21432 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 35 ∨ ¬ v 17 ∨ ¬ v 33 ∨ v 508 ∨ v 6 ∨ v 21 ∨ v 548 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b102 : ¬ v 102 := u8x4 (d20742 v h) b38 (neg2 b95) b355 b307 (neg2 b86) b547 b548
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d21433 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 173 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b508 : ¬ v 508 := u5x0 (d21428 v h) b21 b20 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b17 : v 17 := u5x0 (d21429 v h) b21 b20 b60 (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b95 : ¬ v 95 := u10x0 (d21432 v h) b35 (neg2 b17) (neg2 b33) b508 b6 b21 b548 b60 (neg2 b18)
  have b27 : v 27 := u6x1 (d21431 v h) b95 b21 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d21434 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b508 : ¬ v 508 := u5x0 (d21428 v h) b21 b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b17 : v 17 := u5x0 (d21429 v h) b21 b20 b60 (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b95 : ¬ v 95 := u10x0 (d21432 v h) b35 (neg2 b17) (neg2 b33) b508 b6 b21 b548 b60 (neg2 b18)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b78 : v 78 := u6x0 (d21433 v h) (neg2 b173) b21 b20 b60 (neg2 b18)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u9x1 (d20943 v h) b4 b6 b544 b444 b543 b411 b443 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b81 : ¬ v 81 := u5x1 (d18936 v h) b157 b159 b34 b158
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b299 : ¬ v 299 := u8x0 (d12128 v h) b576 b444 b575 b443 b23 b21 (neg2 b93)
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b86 : v 86 := u2x1 h.g10.c937 (neg2 b182)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  exact u6x6 (d10202 v h) b22 (neg2 b305) b576 b578 b575 (neg2 b93)

theorem d21435 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x0 (d21362 v h) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u5x0 (d21428 v h) b21 b20 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b17 : v 17 := u5x0 (d21429 v h) b21 b20 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b95 : ¬ v 95 := u10x0 (d21432 v h) b35 (neg2 b17) (neg2 b33) b508 b6 b21 b548 b60 (neg2 b18)
  have b27 : v 27 := u6x1 (d21431 v h) b95 b21 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b173 : ¬ v 173 := u5x0 (d21434 v h) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  exact u6x6 (d21309 v h) b88 b95 b81 b21 b60 (neg2 b18)

theorem d21436 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b177 : v 177 := u7x1 (d21304 v h) (neg2 b173) b5 b17 b20 b60 (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  exact u2x2 h.g10.c924 (neg2 b177) (neg2 b84)

theorem d21437 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b604 : ¬ v 604 := u2x0 (d18706 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b68 : v 68 := u5x0 (d21436 v h) b17 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b177 : ¬ v 177 := u7x0 (d21303 v h) b59 b5 b17 b20 b60 (neg2 b18)
  have b179 : v 179 := u8x1 (d21329 v h) b17 b59 (neg2 b68) b5 b20 b60 (neg2 b18)
  have b323 : ¬ v 323 := u8x1 (d21396 v h) b17 b5 b59 (neg2 b68) b20 b60 (neg2 b18)
  have b173 : ¬ v 173 := u7x0 (d21304 v h) b177 b5 b17 b20 b60 (neg2 b18)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b22 : v 22 := u10x0 (d20743 v h) b24 (neg2 b100) (neg2 b86) b603 b547 b604 b548 b444 b443
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u7x7 (d16049 v h) (neg2 b22) (neg2 b43) (neg2 b19) (neg2 b2) b402 (neg2 b68) (neg2 b18)

theorem d21438 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 25 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b7 : v 7 := u6x2 (d21289 v h) b87 b94 b20 (neg2 b2) (neg2 b18)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d21439 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 78 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b24 : ¬ v 24 := u7x5 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 b81
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b10 : v 10 := u5x2 (d18782 v h) b252 b81 b254 b253
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b353 : ¬ v 353 := u5x0 (d18891 v h) (neg2 b92) b358 b12 b355
  have b305 : ¬ v 305 := u5x0 (d18802 v h) b310 b307 (neg2 b92) b12
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  exact u5x5 (d10151 v h) b305 b554 b552 b551 (neg2 b87)

theorem d21440 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 136 ∨ v 35 ∨ v 27 ∨ v 253 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b7 : v 7 := u13x7 (d21281 v h) b94 (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b87 : v 87 := u17x0 (d20891 v h) b94 (neg2 b93) b253 b291 b339 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443
  have b8 : ¬ v 8 := u8x0 (d18756 v h) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6) b27
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b138 : ¬ v 138 := u16x5 (d19533 v h) b576 b35 b4 b19 b34 (neg2 b3) b8 b571 b575 b444 b411 (neg2 b93) (neg2 b102) (neg2 b17) b612
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d21441 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 101 ∨ v 25 ∨ v 26 ∨ v 580 ∨ v 608 ∨ v 207 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b323 : ¬ v 323 := u9x1 (d21123 v h) b3 b25 b26 b580 b608 b207 (neg2 b58) b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b329 : ¬ v 329 := u3x1 h.g38.c3413 (neg2 b610) b26
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d21442 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b3 : v 3 := u9x0 (d21441 v h) (neg2 b101) b25 b26 b580 b608 b207 (neg2 b58) b60
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b8 : ¬ v 8 := u8x0 (d18756 v h) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6) b27
  have b7 : v 7 := u13x7 (d21281 v h) b94 (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b15 : ¬ v 15 := u13x0 (d21277 v h) (neg2 b3) b8 (neg2 b5) b253 (neg2 b173) (neg2 b17) (neg2 b102) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b136 : v 136 := u12x1 (d21440 v h) (neg2 b3) b35 b27 b253 (neg2 b6) (neg2 b5) (neg2 b173) (neg2 b508) b20 b60 (neg2 b18)
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  exact u9x9 (d18751 v h) (neg2 b88) b35 b443 b444 (neg2 b102) b339 b291 b289 b337

theorem d21443 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b3 : v 3 := u9x0 (d21441 v h) (neg2 b101) b25 b26 b580 b608 b207 (neg2 b58) b60
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b78 : v 78 := u10x1 (d21439 v h) b88 b95 (neg2 b6) (neg2 b5) (neg2 b173) (neg2 b508) b20 b60 (neg2 b18)
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d21444 (v : Nat → Prop) (h : Inputs v) : v 247 ∨ ¬ v 193 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 81 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b247 : ¬ v 247 := fun z => rejected (Or.inl z)
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b222 : v 222 := u8x3 (d19100 v h) (neg2 b193) b20 b81 (neg2 b2) (neg2 b18) b247 b9
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  exact u5x5 (d18782 v h) b252 b81 b10 b254 b253

theorem d21445 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 253 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 10 ∨ ¬ v 3 ∨ v 223 ∨ v 81 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d21446 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b3 : v 3 := u9x0 (d21441 v h) (neg2 b101) b25 b26 b580 b608 b207 (neg2 b58) b60
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b27 : v 27 := u9x0 (d21442 v h) b95 (neg2 b6) (neg2 b5) (neg2 b173) (neg2 b508) b20 b60 (neg2 b18)
  have b88 : v 88 := u9x0 (d21443 v h) b95 (neg2 b6) (neg2 b5) (neg2 b173) (neg2 b508) b20 b60 (neg2 b18)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b11 : ¬ v 11 := u12x0 (d21445 v h) b253 (neg2 b6) (neg2 b5) b10 (neg2 b3) b223 b81 (neg2 b17) b20 (neg2 b2) (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b24 : ¬ v 24 := u7x5 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 b81
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b193 : ¬ v 193 := u10x1 (d21444 v h) b247 b95 (neg2 b6) (neg2 b5) (neg2 b3) b81 b20 b60 (neg2 b18)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b8 : v 8 := u13x2 (d21277 v h) (neg2 b15) (neg2 b3) (neg2 b5) b253 (neg2 b173) (neg2 b17) (neg2 b102) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b79 : ¬ v 79 := u6x2 (d18547 v h) b24 b32 (neg2 b93) (neg2 b102) b20
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d21447 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b3 : v 3 := u9x0 (d21441 v h) (neg2 b101) b25 b26 b580 b608 b207 (neg2 b58) b60
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b95 : v 95 := u8x0 (d21446 v h) (neg2 b6) (neg2 b5) (neg2 b173) (neg2 b508) b20 b60 (neg2 b18)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b87 : ¬ v 87 := u8x1 (d17745 v h) b33 b328 b280 b25 (neg2 b95) b1 (neg2 b58)
  have b88 : ¬ v 88 := u9x0 (d20853 v h) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b218 : v 218 := u8x6 (d19565 v h) b223 b217 b8 b20 b222 (neg2 b17) (neg2 b3)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b248 : v 248 := u7x3 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b247 (neg2 b24) b81
  exact u2x2 h.g13.c1204 (neg2 b248) b13

theorem d21448 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 10 ∨ ¬ v 101 ∨ v 25 ∨ v 26 ∨ ¬ v 29 ∨ v 608 ∨ v 444 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u6x2 (d20635 v h) b26 b608 (neg2 b101) b444 b6
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b329 : ¬ v 329 := u3x1 h.g38.c3413 (neg2 b610) b26
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d21449 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 5 ∨ ¬ v 6 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 173 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u9x0 (d19763 v h) b339 (neg2 b58) b5 b443 b27 (neg2 b101) b444 b291
  exact u14x14 (d20896 v h) b87 (neg2 b173) b94 (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) (neg2 b508) b20 b10 (neg2 b68) b444 (neg2 b58) b443

theorem d21450 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b3 : v 3 := u9x0 (d21441 v h) (neg2 b101) b25 b26 b580 b608 b207 (neg2 b58) b60
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b6 : v 6 := u10x0 (d21448 v h) b10 (neg2 b101) b25 b26 (neg2 b29) b608 b444 (neg2 b58) b60
  have b5 : ¬ v 5 := u7x1 (d21447 v h) (neg2 b6) (neg2 b173) (neg2 b508) b20 b60 (neg2 b18)
  have b27 : v 27 := u11x0 (d21449 v h) b5 (neg2 b6) b10 (neg2 b3) (neg2 b173) (neg2 b68) (neg2 b508) (neg2 b17) b20 (neg2 b58)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b275 : ¬ v 275 := u5x1 (d10488 v h) b25 b610 b608 (neg2 b101)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b430 : v 430 := u5x3 (d9913 v h) (neg2 b63) (neg2 b379) b10 b429
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d21451 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 10 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 172 ∨ v 81 ∨ ¬ v 58 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d21452 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 289 ∨ v 337 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 172 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b8 : ¬ v 8 := u8x0 (d18756 v h) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6) b27
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  exact u9x9 (d19105 v h) (neg2 b86) (neg2 b101) b27 (neg2 b94) b337 b443 b444 b289 b19

theorem d21453 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 78 ∨ v 10 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d21454 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 333 ∨ v 285 ∨ v 34 ∨ ¬ v 88 ∨ v 331 ∨ v 283 ∨ v 26 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u10x10 (d19505 v h) b283 b331 b285 b286 b334 b34 b411 b333 (neg2 b88) b60

theorem d21455 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b137 : ¬ v 137 := u9x0 (d21451 v h) b10 b95 (neg2 b6) (neg2 b5) (neg2 b172) b81 (neg2 b58) (neg2 b2)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b88 : v 88 := u7x0 (d21453 v h) (neg2 b78) b10 b95 (neg2 b6) (neg2 b5) (neg2 b58)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b94 : v 94 := u13x0 (d21281 v h) (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b7 b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  exact u9x9 (d20088 v h) b34 (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411

theorem d21456 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b3 : ¬ v 3 := u8x0 (d21455 v h) b95 (neg2 b6) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b323 : ¬ v 323 := u9x1 (d21123 v h) b3 b25 b26 b580 b608 b207 (neg2 b58) b60
  have b101 : ¬ v 101 := u9x1 (d21441 v h) b3 b25 b26 b580 b608 b207 (neg2 b58) b60
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b10 : v 10 := u9x1 (d21451 v h) (neg2 b137) b95 (neg2 b6) (neg2 b5) (neg2 b172) b81 (neg2 b58) (neg2 b2)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  exact u3x3 h.g25.c2196 (neg2 b414) (neg2 b359) b14

theorem d21457 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 35 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 95 ∨ ¬ v 6 ∨ v 19 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u19x19 (d21293 v h) (neg2 b95) (neg2 b3) b19 b193 (neg2 b68) (neg2 b172) b59 b277 b33 (neg2 b102) (neg2 b34) b35 b612 (neg2 b6) b444 b443 (neg2 b378) (neg2 b380) (neg2 b2)

theorem d21458 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b95 : v 95 := u7x0 (d21456 v h) (neg2 b6) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b102 : v 102 := u11x0 (d19099 v h) (neg2 b5) b81 (neg2 b2) b247 (neg2 b18) (neg2 b6) (neg2 b17) b252 b257 (neg2 b3)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b35 : ¬ v 35 := u17x8 (d21327 v h) (neg2 b3) (neg2 b95) (neg2 b86) (neg2 b68) b138 (neg2 b17) (neg2 b5) (neg2 b102) (neg2 b29) b580 b612 b81 (neg2 b6) b20 b60 (neg2 b18)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b34 : ¬ v 34 := u11x0 (d21457 v h) b35 (neg2 b102) (neg2 b3) (neg2 b95) (neg2 b6) b19 (neg2 b508) b20 b60 (neg2 b18)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b8 : v 8 := u16x1 (d21313 v h) (neg2 b85) (neg2 b3) (neg2 b38) b79 b247 (neg2 b86) b4 (neg2 b5) (neg2 b17) b34 (neg2 b102) b612 (neg2 b6) b20 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b27 : v 27 := u8x7 (d18756 v h) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b101 : v 101 := u7x3 (d19084 v h) b7 (neg2 b2) b222 b212 (neg2 b18) b20
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b16 : ¬ v 16 := u11x0 (d20906 v h) (neg2 b5) (neg2 b86) (neg2 b94) (neg2 b27) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b365 : ¬ v 365 := u3x1 h.g31.c2742 (neg2 b546) b16
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d21459 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : ¬ v 137 := u8x0 (d21458 v h) (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b95 : v 95 := u7x0 (d21456 v h) (neg2 b6) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b35 : ¬ v 35 := u17x8 (d21327 v h) (neg2 b3) (neg2 b95) (neg2 b86) (neg2 b68) b138 (neg2 b17) (neg2 b5) (neg2 b102) (neg2 b29) b580 b612 b81 (neg2 b6) b20 b60 (neg2 b18)
  exact u9x9 (d18265 v h) b35 (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444

theorem d21460 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 102 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 257 ∨ v 81 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u11x11 (d19099 v h) b102 (neg2 b5) b81 (neg2 b2) b247 (neg2 b18) (neg2 b6) (neg2 b17) b252 b257 (neg2 b3)

theorem d21461 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b137 : ¬ v 137 := u8x0 (d21458 v h) (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b27 : v 27 := u10x0 (d21452 v h) b289 b337 (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b172) b20 b60 (neg2 b18)
  have b102 : ¬ v 102 := u8x0 (d21459 v h) (neg2 b3) (neg2 b6) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b88 : v 88 := u10x0 (d21460 v h) b102 (neg2 b3) (neg2 b6) (neg2 b5) b257 b81 (neg2 b17) (neg2 b2) (neg2 b18)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b101 : ¬ v 101 := u16x0 (d18581 v h) b33 (neg2 b88) b283 b331 b279 b327 b25 b325 b277 (neg2 b2) b333 b285 b26 b411 (neg2 b378)
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b212 : v 212 := u7x4 (d19084 v h) b7 (neg2 b2) b222 b101 (neg2 b18) b20
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  exact u12x12 (d20376 v h) (neg2 b11) (neg2 b88) (neg2 b12) (neg2 b87) (neg2 b35) (neg2 b508) (neg2 b27) (neg2 b94) (neg2 b3) (neg2 b78) (neg2 b58) (neg2 b6)

theorem d21462 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b323 : ¬ v 323 := u9x1 (d21123 v h) b3 b25 b26 b580 b608 b207 (neg2 b58) b60
  have b101 : ¬ v 101 := u9x1 (d21441 v h) b3 b25 b26 b580 b608 b207 (neg2 b58) b60
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d21464 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 101 ∨ ¬ v 5 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 172 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d21465 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b3 : v 3 := u5x0 (d21462 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b6 : ¬ v 6 := u7x1 (d21461 v h) (neg2 b3) (neg2 b5) (neg2 b508) b20 b60 (neg2 b18)
  have b101 : ¬ v 101 := u10x2 (d21448 v h) b6 b10 b25 b26 (neg2 b29) b608 b444 (neg2 b58) b60
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b27 : v 27 := u9x0 (d21464 v h) b101 (neg2 b5) b10 (neg2 b3) (neg2 b172) (neg2 b17) b20 (neg2 b2)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45) (neg2 b47)

theorem d21466 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 253 ∨ ¬ v 6 ∨ v 217 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 172 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b252 : v 252 := u10x5 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b217 b20 (neg2 b68) b10
  have b8 : v 8 := u7x0 (d19059 v h) b94 (neg2 b3) b217 b20 (neg2 b17) b222
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  exact u3x3 h.g10.c902 (neg2 b172) (neg2 b88) b35

theorem d21467 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 94 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 217 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 86 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b101 : ¬ v 101 := u8x4 (d20900 v h) b5 (neg2 b94) b27 b19 b444 (neg2 b58) b443
  have b35 : v 35 := u10x0 (d18749 v h) (neg2 b102) b443 b289 b19 (neg2 b94) b444 b337 b27 (neg2 b86)
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d21468 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 5 ∨ v 25 ∨ ¬ v 29 ∨ v 580 ∨ v 608 ∨ v 207 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b275 : ¬ v 275 := u7x1 (d19578 v h) b610 b207 b580 b582 b25 b608
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d21469 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 6 ∨ v 27 ∨ v 217 ∨ v 5 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 172 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b94 : v 94 := u10x0 (d21466 v h) b253 (neg2 b6) b217 b10 (neg2 b3) (neg2 b172) (neg2 b68) (neg2 b17) b20
  exact u11x11 (d21467 v h) b27 (neg2 b94) (neg2 b102) (neg2 b6) b217 b5 (neg2 b3) (neg2 b86) (neg2 b17) b20 (neg2 b58)

theorem d21470 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 95 ∨ ¬ v 6 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 172 ∨ v 59 ∨ ¬ v 508 ∨ v 325 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  exact u13x13 (d21353 v h) (neg2 b3) b325 (neg2 b17) (neg2 b172) (neg2 b95) b59 b5 (neg2 b102) (neg2 b35) (neg2 b508) (neg2 b6) b20 (neg2 b58)

theorem d21471 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b5 : ¬ v 5 := u5x0 (d21465 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b27 : ¬ v 27 := u8x0 (d21468 v h) b5 b25 (neg2 b29) b580 b608 b207 (neg2 b58)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b3 : v 3 := u5x0 (d21462 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b95 : v 95 := u12x0 (d21469 v h) (neg2 b6) b27 b217 b5 b10 (neg2 b3) (neg2 b172) (neg2 b68) (neg2 b17) b20 (neg2 b58)
  have b102 : ¬ v 102 := u12x0 (d21470 v h) (neg2 b95) (neg2 b6) b5 (neg2 b3) (neg2 b172) b59 (neg2 b508) b325 (neg2 b17) b20 (neg2 b58)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u8x4 (d20900 v h) b5 (neg2 b94) b27 b19 b444 (neg2 b58) b443
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  exact u5x5 (d18776 v h) b9 b249 b247 b248 (neg2 b58)

theorem d21472 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 333 ∨ v 285 ∨ v 331 ∨ v 283 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 7 ∨ v 10 ∨ v 81 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b88 : ¬ v 88 := u9x1 (d20088 v h) b34 b333 b285 b331 b283 (neg2 b102) b60 b411
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u8x8 (d18761 v h) (neg2 b7) b81 b247 b252 b9 b95 b10 (neg2 b8)

theorem d21473 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b68 : v 68 := u5x0 (d21438 v h) b25 b20 b60 (neg2 b18)
  have b173 : ¬ v 173 := u5x0 (d21450 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b3 : v 3 := u5x0 (d21462 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b5 : ¬ v 5 := u5x0 (d21465 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b27 : ¬ v 27 := u8x0 (d21468 v h) b5 b25 (neg2 b29) b580 b608 b207 (neg2 b58)
  have b6 : ¬ v 6 := u5x0 (d21471 v h) (neg2 b508) b20 b60 (neg2 b18)
  have b136 : v 136 := u7x5 (d21078 v h) b6 b27 b26 b608 b444 b443
  have b101 : ¬ v 101 := u6x3 (d20635 v h) b26 b608 b27 b444 b6
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b34 : ¬ v 34 := u6x0 (d20740 v h) b212 b222 b101 (neg2 b2) (neg2 b18)
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b95 : v 95 := u12x0 (d21472 v h) b333 b285 b331 b283 (neg2 b8) b34 (neg2 b7) b10 b81 b411 b60
  have b102 : ¬ v 102 := u11x3 (d21412 v h) b27 (neg2 b17) (neg2 b95) b5 (neg2 b68) (neg2 b508) b6 b20 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d21474 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b25 : v 25 := u5x1 (d21438 v h) b68 b20 b60 (neg2 b18)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  exact u3x3 (d19924 v h) b29 b208 b207

theorem d21475 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 192 ∨ v 79 ∨ v 223 ∨ v 94 ∨ v 95 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : v 7 := u13x7 (d21281 v h) b94 (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b11 : ¬ v 11 := u12x0 (d21445 v h) b253 (neg2 b6) (neg2 b5) b10 (neg2 b3) b223 b81 (neg2 b17) b20 (neg2 b2) (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  exact u10x10 (d21444 v h) b247 (neg2 b193) b95 (neg2 b6) (neg2 b5) (neg2 b3) b81 b20 b60 (neg2 b18)

theorem d21476 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 137 ∨ v 8 ∨ ¬ v 3 ∨ v 4 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b136 : ¬ v 136 := u5x2 (d9041 v h) (neg2 b81) (neg2 b68) (neg2 b17) (neg2 b18)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u16x16 (d19533 v h) b576 b35 b4 b19 b34 (neg2 b138) (neg2 b3) b8 b571 b575 b444 b411 (neg2 b93) (neg2 b102) (neg2 b17) b612

theorem d21477 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 95 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b8 : ¬ v 8 := u8x0 (d18756 v h) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6) b27
  have b85 : ¬ v 85 := u8x1 (d19760 v h) b4 b508 b507 b60 (neg2 b379) b8 b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  have b81 : ¬ v 81 := u15x0 (d21476 v h) (neg2 b93) (neg2 b102) b137 b8 (neg2 b3) b4 b19 (neg2 b6) (neg2 b68) (neg2 b17) b576 b444 (neg2 b58) (neg2 b18)
  have b11 : ¬ v 11 := u12x0 (d21445 v h) b253 (neg2 b6) (neg2 b5) b10 (neg2 b3) b223 b81 (neg2 b17) b20 (neg2 b2) (neg2 b18)
  have b192 : v 192 := u12x1 (d21475 v h) b81 b79 b223 b94 b95 (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b24 : ¬ v 24 := u7x5 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 b81
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  exact u4x4 (d18864 v h) b224 b223 b222 b20

theorem d21478 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 137 ∨ v 8 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 5 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b101 : v 101 := u9x1 (d21464 v h) b27 (neg2 b5) b10 (neg2 b3) (neg2 b172) (neg2 b17) b20 (neg2 b2)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  exact u9x9 (d19105 v h) (neg2 b86) (neg2 b101) b27 (neg2 b94) b337 b443 b444 b289 b19

theorem d21479 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b8 : ¬ v 8 := u8x0 (d18756 v h) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6) b27
  have b85 : ¬ v 85 := u8x1 (d19760 v h) b4 b508 b507 b60 (neg2 b379) b8 b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b173 : v 173 := u9x0 (d21478 v h) b137 b8 b27 (neg2 b3) (neg2 b5) b20 b60 (neg2 b18)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b95 : v 95 := u9x1 (d21477 v h) (neg2 b173) b27 (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u8x8 (d17745 v h) b33 (neg2 b87) b328 b280 b25 (neg2 b95) b1 (neg2 b58)

theorem d21480 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 94 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b7 : v 7 := u6x2 (d21289 v h) b87 b94 b20 (neg2 b2) (neg2 b18)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d21481 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 94 ∨ ¬ v 173 ∨ v 95 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b87 : v 87 := u9x0 (d21480 v h) b94 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17) b20 (neg2 b2) (neg2 b18)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b81 : ¬ v 81 := u15x0 (d21476 v h) (neg2 b93) (neg2 b102) b137 b8 (neg2 b3) b4 b19 (neg2 b6) (neg2 b68) (neg2 b17) b576 b444 (neg2 b58) (neg2 b18)
  have b7 : v 7 := u13x7 (d21281 v h) b94 (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b92 : ¬ v 92 := u18x6 (d21214 v h) b8 b35 b443 b411 b26 (neg2 b21) b94 b4 (neg2 b3) (neg2 b17) (neg2 b101) (neg2 b29) b507 b20 b444 b508 b60
  have b79 : ¬ v 79 := u19x0 (d21215 v h) b81 (neg2 b27) b35 b443 b10 (neg2 b21) b253 b291 b339 b248 b19 (neg2 b6) (neg2 b102) b20 b444 (neg2 b93) (neg2 b2) (neg2 b18)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b192 : v 192 := u12x1 (d21475 v h) b81 b79 b223 b94 b95 (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  exact u12x12 (d21316 v h) (neg2 b136) b339 b291 (neg2 b86) (neg2 b68) b19 (neg2 b17) b340 b292 b444 b443 (neg2 b18)

theorem d21482 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 173 ∨ v 95 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b8 : v 8 := u10x0 (d21481 v h) b94 (neg2 b173) b95 (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  exact u13x13 (d21281 v h) b94 (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b7 b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)

theorem d21483 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 95 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b94 : v 94 := u9x0 (d21482 v h) (neg2 b173) b95 (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b33 : ¬ v 33 := u11x0 (d20369 v h) b612 b508 (neg2 b24) (neg2 b102) (neg2 b3) (neg2 b17) (neg2 b377) b444 b443 (neg2 b6)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  exact u9x9 (d20853 v h) (neg2 b88) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)

theorem d21484 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 172 ∨ v 138 ∨ v 253 ∨ v 248 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b87 : v 87 := u9x0 (d21480 v h) b94 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17) b20 (neg2 b2) (neg2 b18)
  have b217 : v 217 := u10x3 (d21466 v h) b94 b253 (neg2 b6) b10 (neg2 b3) (neg2 b172) (neg2 b68) (neg2 b17) b20
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  exact u7x7 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 (neg2 b24) b81

theorem d21486 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 153 ∨ ¬ v 172 ∨ v 138 ∨ v 95 ∨ v 26 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b81 : v 81 := u9x6 (d21451 v h) (neg2 b137) b10 b95 (neg2 b6) (neg2 b5) (neg2 b172) (neg2 b58) (neg2 b2)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  exact u3x3 (d18658 v h) (neg2 b8) (neg2 b33) (neg2 b3)

theorem d21487 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b173 : ¬ v 173 := u8x0 (d21483 v h) b95 (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b94 : v 94 := u15x0 (d21484 v h) (neg2 b172) b138 b253 b248 b26 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b68) (neg2 b17) (neg2 b21) b20 (neg2 b2) (neg2 b18)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b78 : v 78 := u15x0 (d21486 v h) b153 (neg2 b172) b138 b95 b26 b10 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b68) b508 (neg2 b58) (neg2 b2) b60
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b88 : v 88 := u7x0 (d21453 v h) (neg2 b78) b10 b95 (neg2 b6) (neg2 b5) (neg2 b58)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b34 : v 34 := u9x0 (d20088 v h) (neg2 b88) b333 b285 b331 b283 (neg2 b102) b60 b411
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d21488 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b95 : v 95 := u7x0 (d21487 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b87 : v 87 := u9x0 (d21480 v h) b94 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17) b20 (neg2 b2) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b33 : v 33 := u8x0 (d17745 v h) (neg2 b87) b328 b280 b25 (neg2 b95) b1 (neg2 b58)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b138 : ¬ v 138 := u3x0 h.g9.c771 (neg2 b95) b34
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u12x12 (d21316 v h) (neg2 b136) b339 b291 (neg2 b86) (neg2 b68) b19 (neg2 b17) b340 b292 b444 b443 (neg2 b18)

theorem d21489 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 279 ∨ v 327 ∨ ¬ v 95 ∨ ¬ v 27 ∨ v 10 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 508 ∨ v 1 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b87 : ¬ v 87 := u8x4 (d20236 v h) b33 b279 b327 b25 (neg2 b102) b1 (neg2 b58)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29) (neg2 b32)

theorem d21490 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 29 ∨ ¬ v 101 ∨ ¬ v 102 ∨ ¬ v 86 ∨ v 333 ∨ v 285 ∨ v 138 ∨ v 153 ∨ ¬ v 95 ∨ v 26 ∨ v 10 ∨ v 4 ∨ v 19 ∨ ¬ v 68 ∨ v 508 ∨ ¬ v 17 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b136 : ¬ v 136 := u12x0 (d21316 v h) b339 b291 (neg2 b86) (neg2 b68) b19 (neg2 b17) b340 b292 b444 b443 (neg2 b18)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b78 : ¬ v 78 := u7x1 (d19601 v h) b26 (neg2 b101) b333 b285 b4 (neg2 b85)
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  exact u10x10 (d19270 v h) (neg2 b85) b351 b507 b303 b301 b349 b508 b352 b304 b10

theorem d21491 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b95 : v 95 := u7x0 (d21487 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b94 : v 94 := u7x0 (d21488 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b173 : ¬ v 173 := u16x0 (d21489 v h) b279 b327 (neg2 b95) (neg2 b27) b10 (neg2 b3) (neg2 b5) (neg2 b6) b508 b1 (neg2 b21) b20 (neg2 b58) (neg2 b2) b60
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b29 : v 29 := u3x2 (d19526 v h) (neg2 b101) (neg2 b94)
  have b35 : v 35 := u20x0 (d21490 v h) (neg2 b29) (neg2 b101) (neg2 b102) (neg2 b86) b333 b285 b138 b153 (neg2 b95) b26 b10 b4 b19 (neg2 b68) b508 (neg2 b17) b444 (neg2 b58) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  exact u5x5 (d10590 v h) b9 b375 b373 (neg2 b299) (neg2 b379)

theorem d21492 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 218 ∨ v 101 ∨ v 222 ∨ v 138 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u7x7 (d19084 v h) b7 (neg2 b2) b222 b101 b212 (neg2 b18) b20

theorem d21493 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b95 : v 95 := u7x0 (d21487 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b94 : v 94 := u7x0 (d21488 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b173 : ¬ v 173 := u16x0 (d21489 v h) b279 b327 (neg2 b95) (neg2 b27) b10 (neg2 b3) (neg2 b5) (neg2 b6) b508 b1 (neg2 b21) b20 (neg2 b58) (neg2 b2) b60
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b101 : ¬ v 101 := u8x0 (d21491 v h) (neg2 b102) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b136 : v 136 := u12x0 (d21492 v h) b218 b101 b222 b138 b26 (neg2 b5) (neg2 b6) (neg2 b68) b20 (neg2 b2) (neg2 b18)
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b38 : v 38 := u8x0 (d20742 v h) (neg2 b95) b355 b307 (neg2 b102) (neg2 b86) b547 b548
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  exact u11x11 (d21377 v h) (neg2 b38) (neg2 b35) b307 b355 b289 b337 (neg2 b86) (neg2 b5) b20 b60 (neg2 b18)

theorem d21494 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 138 ∨ ¬ v 3 ∨ v 4 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b136 : ¬ v 136 := u5x2 (d9041 v h) (neg2 b81) (neg2 b68) (neg2 b17) (neg2 b18)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u8x8 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10

theorem d21495 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b27 : v 27 := u7x0 (d21479 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b95 : v 95 := u7x0 (d21487 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b94 : v 94 := u7x0 (d21488 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b173 : ¬ v 173 := u16x0 (d21489 v h) b279 b327 (neg2 b95) (neg2 b27) b10 (neg2 b3) (neg2 b5) (neg2 b6) b508 b1 (neg2 b21) b20 (neg2 b58) (neg2 b2) b60
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b102 : ¬ v 102 := u7x0 (d21493 v h) (neg2 b3) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u7x0 (d21494 v h) b138 (neg2 b3) b4 b20 b60 (neg2 b18)
  have b88 : v 88 := u10x0 (d21460 v h) b102 (neg2 b3) (neg2 b6) (neg2 b5) b257 b81 (neg2 b17) (neg2 b2) (neg2 b18)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b137 : ¬ v 137 := u5x1 (d5685 v h) (neg2 b88) (neg2 b172) (neg2 b5) (neg2 b2)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b101 : ¬ v 101 := u10x0 (d21454 v h) b333 b285 b34 (neg2 b88) b331 b283 b26 b411 b60
  have b217 : v 217 := u7x1 (d20207 v h) b101 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b212 : v 212 := u7x4 (d19084 v h) b7 (neg2 b2) b222 b101 (neg2 b18) b20
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d21496 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 280 ∨ v 328 ∨ v 154 ∨ v 25 ∨ v 26 ∨ v 78 ∨ v 3 ∨ v 1 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d21497 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b3 : ¬ v 3 := u6x0 (d21495 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b87 : ¬ v 87 := u10x0 (d21496 v h) b280 b328 b154 b25 b26 b78 b3 b1 (neg2 b58)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b7 : v 7 := u6x2 (d21289 v h) b87 b94 b20 (neg2 b2) (neg2 b18)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b10 : ¬ v 10 := u4x0 h.g2.c193 (neg2 b16) (neg2 b21) (neg2 b24)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : ¬ v 85 := u8x1 (d19760 v h) b4 b508 b507 b60 (neg2 b379) b8 b10
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d21498 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 154 ∨ ¬ v 94 ∨ v 78 ∨ v 3 ∨ v 325 ∨ v 277 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b29 : v 29 := u3x2 (d19526 v h) (neg2 b101) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b275 : ¬ v 275 := u6x0 (d18788 v h) b277 b280 b279 b3 (neg2 b85)
  have b323 : ¬ v 323 := u6x3 (d18790 v h) b325 b328 b3 (neg2 b85) b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d21499 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 95 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b94 : v 94 := u6x0 (d21497 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b3 : ¬ v 3 := u6x0 (d21495 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b101 : ¬ v 101 := u11x0 (d21498 v h) b154 (neg2 b94) b78 b3 b325 b277 (neg2 b17) (neg2 b21) (neg2 b58) (neg2 b18)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  exact u9x9 (d21451 v h) (neg2 b137) b10 b95 (neg2 b6) (neg2 b5) (neg2 b172) b81 (neg2 b58) (neg2 b2)

theorem d21500 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 94 ∨ v 78 ∨ v 3 ∨ v 325 ∨ v 277 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  exact u11x11 (d21498 v h) (neg2 b101) b154 (neg2 b94) b78 b3 b325 b277 (neg2 b17) (neg2 b21) (neg2 b58) (neg2 b18)

theorem d21501 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b3 : ¬ v 3 := u6x0 (d21495 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b94 : v 94 := u6x0 (d21497 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b101 : ¬ v 101 := u10x0 (d21500 v h) (neg2 b94) b78 b3 b325 b277 (neg2 b17) (neg2 b21) (neg2 b58) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b10 : v 10 := u7x0 (d21499 v h) b95 (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b26 : v 26 := u12x5 (d21492 v h) b136 b218 b101 b222 b138 (neg2 b5) (neg2 b6) (neg2 b68) b20 (neg2 b2) (neg2 b18)
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b87 : ¬ v 87 := u10x1 (d20696 v h) (neg2 b102) b303 b351 b301 b349 b29 b507 b37 b508
  have b212 : v 212 := u7x4 (d19084 v h) b7 (neg2 b2) b222 b101 (neg2 b18) b20
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d21502 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 102 ∨ ¬ v 95 ∨ ¬ v 85 ∨ v 3 ∨ v 508 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  exact u10x10 (d19270 v h) (neg2 b85) b351 b507 b303 b301 b349 b508 b352 b304 b10

theorem d21503 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b3 : ¬ v 3 := u6x0 (d21495 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b94 : v 94 := u6x0 (d21497 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b101 : ¬ v 101 := u10x0 (d21500 v h) (neg2 b94) b78 b3 b325 b277 (neg2 b17) (neg2 b21) (neg2 b58) (neg2 b18)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b95 : v 95 := u6x0 (d21501 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b102 : v 102 := u2x1 h.g13.c1205 (neg2 b249)
  have b10 : v 10 := u10x0 (d21502 v h) (neg2 b102) (neg2 b95) (neg2 b85) b3 b508 (neg2 b17) (neg2 b21) (neg2 b58) b60
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b26 : v 26 := u12x5 (d21492 v h) b136 b218 b101 b222 b138 (neg2 b5) (neg2 b6) (neg2 b68) b20 (neg2 b2) (neg2 b18)
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b87 : ¬ v 87 := u10x1 (d20696 v h) (neg2 b102) b303 b351 b301 b349 b29 b507 b37 b508
  have b212 : v 212 := u7x4 (d19084 v h) b7 (neg2 b2) b222 b101 (neg2 b18) b20
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d21504 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 138 ∨ v 253 ∨ v 94 ∨ v 10 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b8 : v 8 := u10x6 (d21332 v h) b27 (neg2 b138) (neg2 b173) (neg2 b3) (neg2 b17) b5 b20 (neg2 b58) (neg2 b18)
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b88 : ¬ v 88 := u9x1 (d21381 v h) b19 (neg2 b93) (neg2 b102) b35 b289 b337 b444 b443
  have b252 : v 252 := u10x5 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b217 b20 (neg2 b68) b10
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d21505 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 27 ∨ v 291 ∨ v 339 ∨ ¬ v 173 ∨ v 253 ∨ v 94 ∨ v 10 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 20 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b8 : v 8 := u6x1 (d19530 v h) b94 (neg2 b3) b20 b87 (neg2 b17)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : ¬ v 24 := u20x2 (d18235 v h) (neg2 b8) (neg2 b3) b19 b253 b291 b339 (neg2 b173) (neg2 b93) (neg2 b27) b576 (neg2 b102) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b6) b10
  exact u2x2 h.g12.c1097 (neg2 b224) b24

theorem d21506 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 253 ∨ v 94 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ v 325 ∨ v 277 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b27 : v 27 := u13x0 (d21504 v h) (neg2 b138) b253 b94 b10 (neg2 b3) b5 (neg2 b6) (neg2 b68) (neg2 b17) b20 (neg2 b58) (neg2 b18)
  have b323 : v 323 := u8x0 (d15198 v h) (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59
  have b87 : v 87 := u15x0 (d21505 v h) (neg2 b27) b291 b339 (neg2 b173) b253 b94 b10 (neg2 b3) b5 (neg2 b6) (neg2 b68) (neg2 b17) b20 b443
  have b327 : v 327 := u6x3 (d18814 v h) (neg2 b87) (neg2 b323) b328 b325 b25
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b50 : v 50 := u3x2 h.g9.c773 (neg2 b138) (neg2 b97)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b279 : ¬ v 279 := u3x0 h.g15.c1325 (neg2 b97) b49
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : ¬ v 275 := u6x1 (d18943 v h) (neg2 b87) b277 b25 b280 b279
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d21507 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 173 ∨ v 253 ∨ v 94 ∨ v 10 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b87 : ¬ v 87 := u9x0 (d19763 v h) b339 (neg2 b58) b5 b443 b27 (neg2 b101) b444 b291
  have b8 : v 8 := u11x8 (d21342 v h) b27 b339 b291 (neg2 b173) (neg2 b3) (neg2 b17) b289 b337 b20 b443
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b252 : v 252 := u10x5 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b217 b20 (neg2 b68) b10
  have b88 : ¬ v 88 := u9x1 (d21381 v h) b19 (neg2 b93) (neg2 b102) b35 b289 b337 b444 b443
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d21508 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 95 ∨ v 94 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u5x0 (d21503 v h) (neg2 b6) b20 b60 (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b138 : ¬ v 138 := u14x0 (d21506 v h) b253 b94 (neg2 b3) b5 (neg2 b6) (neg2 b68) b325 b277 (neg2 b17) (neg2 b21) b20 (neg2 b58) (neg2 b18)
  have b81 : ¬ v 81 := u7x0 (d21494 v h) b138 (neg2 b3) b4 b20 b60 (neg2 b18)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b27 : v 27 := u12x0 (d21507 v h) (neg2 b173) b253 b94 b10 (neg2 b3) b5 (neg2 b6) (neg2 b68) (neg2 b17) b20 (neg2 b58)
  have b87 : v 87 := u15x0 (d21505 v h) (neg2 b27) b291 b339 (neg2 b173) b253 b94 b10 (neg2 b3) b5 (neg2 b6) (neg2 b68) (neg2 b17) b20 b443
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b82 : ¬ v 82 := u5x0 (d21337 v h) (neg2 b136) (neg2 b17) (neg2 b68) (neg2 b18)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b88 : v 88 := u15x0 (d21211 v h) (neg2 b27) b367 b319 b81 b10 (neg2 b21) b253 b248 (neg2 b6) (neg2 b102) b20 (neg2 b93) (neg2 b2) (neg2 b18)
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b35 : v 35 := u9x1 (d18751 v h) (neg2 b88) b443 b444 (neg2 b102) b339 b291 b289 b337
  have b39 : v 39 := u8x0 (d21338 v h) b313 b361 (neg2 b93) (neg2 b88) (neg2 b102) b576 b575
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d21509 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 94 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b5 : ¬ v 5 := u5x0 (d21503 v h) (neg2 b6) b20 b60 (neg2 b18)
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b173 : ¬ v 173 := u8x0 (d21508 v h) b95 b94 (neg2 b3) (neg2 b6) b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b217 : v 217 := u10x3 (d21466 v h) b94 b253 (neg2 b6) b10 (neg2 b3) (neg2 b172) (neg2 b68) (neg2 b17) b20
  have b87 : ¬ v 87 := u5x2 (d4125 v h) b5 b9 (neg2 b29) (neg2 b172)
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d21526 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 69 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b68 : v 68 := u3x0 (d18770 v h) b69 b3
  exact u3x3 h.g7.c616 (neg2 b68) (neg2 b78) b3

theorem d21527 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 17 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  exact u3x3 h.g7.c617 (neg2 b68) (neg2 b79) b17

theorem d21531 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 17 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  exact u3x3 h.g7.c624 (neg2 b69) (neg2 b86) b17

theorem d21534 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 18 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  exact u3x3 h.g8.c762 (neg2 b137) (neg2 b86) b18

theorem d21535 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 138 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr z))
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  exact u3x3 (d7336 v h) (neg2 b137) b3 (neg2 b59)

theorem d21545 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 6 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u3x0 h.g10.c907 (neg2 b92) b6
  exact u3x3 (d9424 v h) b6 b173 (neg2 b137)

theorem d21548 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u3x0 (d9050 v h) b20 (neg2 b100)
  exact u3x3 (d13576 v h) b20 b173 (neg2 b69)

theorem d21550 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 207 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  exact u3x3 (d18718 v h) (neg2 b507) (neg2 b243) (neg2 b208)

theorem d21551 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 21 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  exact u3x3 h.g13.c1184 (neg2 b243) (neg2 b93) b21

theorem d21560 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr z)
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  exact u3x3 (d10454 v h) b411 (neg2 b443) (neg2 b138)

theorem d21561 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b411 : v 411 := u2x1 (d21560 v h) (neg2 b443)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  exact u4x4 (d20248 v h) (neg2 b382) (neg2 b411) (neg2 b443) (neg2 b17)

theorem d21567 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b378 : ¬ v 378 := u2x1 (d17453 v h) (neg2 b443)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u5x5 (d11500 v h) (neg2 b94) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)

theorem d21572 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr z)
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d21573 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d21584 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr z)
  have b94 : ¬ v 94 := u2x1 (d21567 v h) (neg2 b443)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  exact u4x4 (d10535 v h) b208 (neg2 b138) b29 b207

theorem d21587 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : v 60 := u2x1 (d21572 v h) (neg2 b443)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b382 : ¬ v 382 := u2x1 (d21561 v h) (neg2 b443)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  exact u4x4 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26) (neg2 b32)

theorem d21588 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : v 60 := u2x1 (d21572 v h) (neg2 b443)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b382 : ¬ v 382 := u2x1 (d21561 v h) (neg2 b443)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d21589 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : v 60 := u2x1 (d21572 v h) (neg2 b443)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b29 : v 29 := u2x1 (d21584 v h) (neg2 b443)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d21591 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 279 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : v 279 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u2x1 (d21573 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u3x3 h.g15.c1320 (neg2 b279) (neg2 b91) b1

theorem d21592 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 327 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : v 327 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u2x1 (d21573 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u3x3 h.g19.c1692 (neg2 b327) (neg2 b91) b1

theorem d21601 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr z)
  have b15 : ¬ v 15 := u2x1 (d21587 v h) (neg2 b443)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  exact u5x5 (d18775 v h) b249 b9 b247 b248 b81

theorem d21604 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 257 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr z)
  have b24 : ¬ v 24 := u2x1 (d21588 v h) (neg2 b443)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : ¬ v 21 := u2x1 (d21589 v h) (neg2 b443)
  have b378 : ¬ v 378 := u2x1 (d17453 v h) (neg2 b443)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  exact u5x5 (d18780 v h) b257 b81 b21 b258 b259

theorem d21614 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected z)
  have b247 : v 247 := u2x1 (d21601 v h) (neg2 b443)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b257 : v 257 := u2x1 (d21604 v h) (neg2 b443)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b70 : v 70 := u2x1 (d20040 v h) (neg2 b443)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d21616 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  exact u3x3 h.g7.c624 (neg2 b69) (neg2 b86) b17

theorem d21643 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b603 : v 603 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr z)
  have b17 : v 17 := u2x1 (d8424 v h) (neg2 b603)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b58 : ¬ v 58 := u2x1 h.g37.c3339 (neg2 b603)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21649 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b603 : v 603 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr z)
  have b70 : v 70 := u2x1 (d21643 v h) (neg2 b603)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g37.c3339 (neg2 b603)
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d21650 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d21658 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b603 : v 603 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : v 60 := u2x1 (d21649 v h) (neg2 b603)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b70 : v 70 := u2x1 (d21643 v h) (neg2 b603)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21663 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 := by
  apply Classical.byContradiction
  intro rejected
  have b603 : v 603 := Classical.byContradiction (fun z => rejected z)
  have b27 : ¬ v 27 := u2x1 (d21658 v h) (neg2 b603)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b70 : v 70 := u2x1 (d21643 v h) (neg2 b603)
  have b19 : ¬ v 19 := u2x1 (d21650 v h) (neg2 b70)
  exact u3x3 h.g38.c3348 (neg2 b603) (neg2 b377) b19

theorem d21665 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr z)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21671 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr z)
  have b70 : v 70 := u2x1 (d21665 v h) (neg2 b575)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d21672 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d21665 v h) (neg2 b575)
  have b19 : ¬ v 19 := u2x1 (d21650 v h) (neg2 b70)
  exact u3x3 h.g34.c3051 (neg2 b575) (neg2 b377) b19

theorem d21682 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected z)
  have b377 : ¬ v 377 := u2x1 (d21672 v h) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b60 : v 60 := u2x1 (d21671 v h) (neg2 b575)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b70 : v 70 := u2x1 (d21665 v h) (neg2 b575)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21684 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : v 547 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr z)
  have b17 : v 17 := u2x1 (d8422 v h) (neg2 b547)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b58 : ¬ v 58 := u2x1 h.g31.c2745 (neg2 b547)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21690 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : v 547 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr z)
  have b70 : v 70 := u2x1 (d21684 v h) (neg2 b547)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g31.c2745 (neg2 b547)
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d21691 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : v 547 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d21684 v h) (neg2 b547)
  have b19 : ¬ v 19 := u2x1 (d21650 v h) (neg2 b70)
  exact u3x3 h.g31.c2754 (neg2 b547) (neg2 b377) b19

theorem d21701 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : v 547 := Classical.byContradiction (fun z => rejected z)
  have b377 : ¬ v 377 := u2x1 (d21691 v h) (neg2 b547)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b60 : v 60 := u2x1 (d21690 v h) (neg2 b547)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b70 : v 70 := u2x1 (d21684 v h) (neg2 b547)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21702 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr z)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u3x3 (d18967 v h) (neg2 b507) b208 b207

theorem d21703 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u3x3 (d21550 v h) (neg2 b243) b207 (neg2 b507)

theorem d21704 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr z)
  have b208 : v 208 := u2x1 (d21702 v h) (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d21706 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b208 : v 208 := u2x1 (d21702 v h) (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  exact u4x4 (d18765 v h) (neg2 b173) (neg2 b208) b443 b444

theorem d21710 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b20 : v 20 := u2x1 (d21704 v h) (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  exact u3x3 (d18721 v h) (neg2 b33) (neg2 b17) (neg2 b20)

theorem d21711 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b444 : v 444 := u2x1 (d21706 v h) (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u2x1 (d21710 v h) (neg2 b507)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  exact u4x4 (d20066 v h) b68 b3 (neg2 b444) b70

theorem d21713 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr z)
  have b243 : ¬ v 243 := u2x1 (d21703 v h) (neg2 b507)
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x1 (d21710 v h) (neg2 b507)
  exact u5x5 (d18880 v h) b112 b114 b113 b58 b17

theorem d21714 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b17 : ¬ v 17 := u2x1 (d21710 v h) (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18910 v h) b69 b68 b17

theorem d21717 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b3 : v 3 := u2x1 (d21711 v h) (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  exact u3x3 (d18658 v h) (neg2 b8) (neg2 b33) (neg2 b3)

theorem d21719 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : v 69 := u2x1 (d21714 v h) (neg2 b507)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d21720 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr z)
  have b69 : v 69 := u2x1 (d21714 v h) (neg2 b507)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  exact u3x3 h.g29.c2545 (neg2 b507) (neg2 b376) b34

theorem d21728 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr z)
  have b18 : ¬ v 18 := u2x1 (d21719 v h) (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  exact u3x3 (d18909 v h) b137 b18 b136

theorem d21731 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b18 : ¬ v 18 := u2x1 (d21719 v h) (neg2 b507)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b112 : v 112 := u2x1 (d21713 v h) (neg2 b507)
  have b84 : v 84 := u2x1 h.g7.c661 (neg2 b112)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  exact u4x4 (d11432 v h) b2 b138 (neg2 b84) b136

theorem d21732 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b34 : v 34 := u2x1 (d21720 v h) (neg2 b507)
  have b2 : v 2 := u2x1 (d21731 v h) (neg2 b507)
  exact u3x3 (d18653 v h) (neg2 b34) (neg2 b7) (neg2 b2)

theorem d21733 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b34 : v 34 := u2x1 (d21720 v h) (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b3 : v 3 := u2x1 (d21711 v h) (neg2 b507)
  exact u4x4 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d21735 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b34 : v 34 := u2x1 (d21720 v h) (neg2 b507)
  have b137 : v 137 := u2x1 (d21728 v h) (neg2 b507)
  have b69 : v 69 := u2x1 (d21714 v h) (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  exact u5x5 (d7036 v h) (neg2 b90) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)

theorem d21736 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b34 : v 34 := u2x1 (d21720 v h) (neg2 b507)
  have b137 : v 137 := u2x1 (d21728 v h) (neg2 b507)
  have b69 : v 69 := u2x1 (d21714 v h) (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  exact u5x5 (d7014 v h) (neg2 b89) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)

theorem d21742 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr z)
  have b89 : ¬ v 89 := u2x1 (d21736 v h) (neg2 b507)
  have b444 : v 444 := u2x1 (d21706 v h) (neg2 b507)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b90 : ¬ v 90 := u2x1 (d21735 v h) (neg2 b507)
  have b243 : ¬ v 243 := u2x1 (d21703 v h) (neg2 b507)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u9x9 (d19620 v h) b90 b89 b576 b313 (neg2 b102) b575 b361 b39 (neg2 b93)

theorem d21747 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b39 : v 39 := u2x1 (d21742 v h) (neg2 b507)
  have b20 : v 20 := u2x1 (d21704 v h) (neg2 b507)
  exact u3x3 (d18674 v h) (neg2 b39) (neg2 b23) (neg2 b20)

theorem d21748 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b39 : v 39 := u2x1 (d21742 v h) (neg2 b507)
  have b3 : v 3 := u2x1 (d21711 v h) (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d21749 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b39 : v 39 := u2x1 (d21742 v h) (neg2 b507)
  have b2 : v 2 := u2x1 (d21731 v h) (neg2 b507)
  have b34 : v 34 := u2x1 (d21720 v h) (neg2 b507)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d21751 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b23 : ¬ v 23 := u2x1 (d21747 v h) (neg2 b507)
  have b444 : v 444 := u2x1 (d21706 v h) (neg2 b507)
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d21752 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b14 : ¬ v 14 := u2x1 (d21748 v h) (neg2 b507)
  have b65 : ¬ v 65 := u2x1 (d21751 v h) (neg2 b507)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  exact u3x3 h.g24.c2171 (neg2 b411) (neg2 b381) b14

theorem d21753 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr z)
  have b14 : ¬ v 14 := u2x1 (d21748 v h) (neg2 b507)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b137 : v 137 := u2x1 (d21728 v h) (neg2 b507)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : ¬ v 8 := u2x1 (d21717 v h) (neg2 b507)
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d21754 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 214 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr z)
  have b13 : ¬ v 13 := u2x1 (d21749 v h) (neg2 b507)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : ¬ v 7 := u2x1 (d21732 v h) (neg2 b507)
  have b112 : v 112 := u2x1 (d21713 v h) (neg2 b507)
  have b84 : v 84 := u2x1 h.g7.c661 (neg2 b112)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  exact u4x4 (d18868 v h) b213 b7 b214 b212

theorem d21758 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr z)
  have b411 : ¬ v 411 := u2x1 (d21752 v h) (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b137 : v 137 := u2x1 (d21728 v h) (neg2 b507)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b219 : v 219 := u2x1 (d21753 v h) (neg2 b507)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b208 : v 208 := u2x1 (d21702 v h) (neg2 b507)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b4 : ¬ v 4 := u2x1 (d21733 v h) (neg2 b507)
  exact u8x8 (d18108 v h) b26 b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411

theorem d21762 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b219 : v 219 := u2x1 (d21753 v h) (neg2 b507)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b3 : v 3 := u2x1 (d21711 v h) (neg2 b507)
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d21764 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b214 : v 214 := u2x1 (d21754 v h) (neg2 b507)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b26 : v 26 := u2x1 (d21758 v h) (neg2 b507)
  have b2 : v 2 := u2x1 (d21731 v h) (neg2 b507)
  exact u4x4 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26) (neg2 b32)

theorem d21781 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected z)
  have b40 : ¬ v 40 := u2x1 (d21762 v h) (neg2 b507)
  have b32 : ¬ v 32 := u2x1 (d21764 v h) (neg2 b507)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  exact u3x3 h.g29.c2550 (neg2 b507) (neg2 b382) b40

theorem d21782 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  exact u4x4 (d8733 v h) (neg2 b475) b443 (neg2 b208) (neg2 b173)

theorem d21783 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected z)
  have b208 : ¬ v 208 := u2x1 (d21782 v h) (neg2 b475)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u4x4 (d19220 v h) (neg2 b475) (neg2 b173) b208 b207

theorem d21784 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr z)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  exact u4x4 (d10398 v h) (neg2 b60) b68 b69 b70

theorem d21786 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  exact u4x4 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d21787 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u5x5 (d11500 v h) (neg2 b94) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)

theorem d21788 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 339 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  exact u4x4 (d11567 v h) (neg2 b339) (neg2 b138) (neg2 b173) (neg2 b18)

theorem d21789 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 291 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b291 : v 291 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  exact u4x4 (d12134 v h) (neg2 b291) (neg2 b138) (neg2 b18) (neg2 b173)

theorem d21791 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21796 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr z)
  have b94 : ¬ v 94 := u2x1 (d21787 v h) b376
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u3x3 (d18930 v h) b101 b208 b207

theorem d21799 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b27 : ¬ v 27 := u2x1 (d21791 v h) b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b101 : v 101 := u2x1 (d21796 v h) b376
  have b291 : ¬ v 291 := u2x1 (d21789 v h) b376
  have b339 : ¬ v 339 := u2x1 (d21788 v h) b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d21804 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr z)
  have b87 : ¬ v 87 := u2x1 (d21799 v h) b376
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b94 : ¬ v 94 := u2x1 (d21787 v h) b376
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  exact u9x9 (d21480 v h) b87 b94 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17) b20 (neg2 b2) (neg2 b18)

theorem d21808 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b20 : v 20 := u2x1 (d21804 v h) b376
  have b70 : v 70 := u2x1 (d21784 v h) b376
  exact u3x3 (d16358 v h) (neg2 b70) (neg2 b8) (neg2 b20)

theorem d21813 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b20 : v 20 := u2x1 (d21804 v h) b376
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d21821 (v : Nat → Prop) (h : Inputs v) : v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected z
  have b7 : ¬ v 7 := u2x1 (d21813 v h) b376
  have b8 : ¬ v 8 := u2x1 (d21808 v h) b376
  have b70 : v 70 := u2x1 (d21784 v h) b376
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b87 : ¬ v 87 := u2x1 (d21799 v h) b376
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : ¬ v 94 := u2x1 (d21787 v h) b376
  exact u7x7 (d19850 v h) (neg2 b5) b217 b8 b7 b94 b212 (neg2 b6)

theorem d21823 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  exact u3x3 (d21526 v h) b3 b69 (neg2 b78)

theorem d21824 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr z)
  have b70 : ¬ v 70 := u2x0 h.g40.c3566 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  exact u3x3 (d18806 v h) b68 b69 b70

end Cached8101.AsymSevenEight
