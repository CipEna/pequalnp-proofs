import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup03

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d8913 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 53 ∨ v 58 ∨ v 35 ∨ v 34 ∨ v 45 ∨ v 20 ∨ v 37 ∨ v 235 ∨ v 17 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b21 : v 21 := u5x0 h.g41.c5338 b37 b45 b53 b235
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b59 : v 59 := u10x4 (d8909 v h) b50 b18 b35 b34 b235 b17 (neg2 b5) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b61 : ¬ v 61 := u4x3 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b59)
  exact u5x5 h.g41.c5421 b29 b37 b45 b53 b61

theorem d8914 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 45 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u10x0 (d8911 v h) b45 b20 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u9x0 (d8912 v h) b58 (neg2 b36) b20 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : v 21 := u5x0 h.g41.c5338 b37 b45 b53 b235
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b50 : v 50 := u14x0 (d8913 v h) b53 b58 b35 b34 b45 b20 b37 b235 b17 (neg2 b9) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b132 : ¬ v 132 := u5x1 h.g39.c5067 b20 b44 b52 b235
  have b27 : v 27 := u9x8 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b244 : ¬ v 244 := u5x4 h.g41.c5420 b29 b37 b45 b53
  have b240 : v 240 := u5x4 h.g41.c5365 b29 b132 b45 b53
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b294 : ¬ v 294 := u2x0 h.g47.c6702 b244
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8915 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u10x0 (d8911 v h) b45 b20 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b58 : v 58 := u10x0 (d8914 v h) b45 b20 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b25 : v 25 := u11x1 (d8910 v h) (neg2 b58) b45 b20 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b21 : v 21 := u13x0 (d8908 v h) b382 b354 b326 b93 b61 b59 b45 b37 b235 b17 (neg2 b9) (neg2 b1)
  have b53 : v 53 := u5x3 h.g41.c5421 b29 b37 b45 b61
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  exact u10x10 (d8909 v h) b50 b18 b35 b34 b59 b235 b17 (neg2 b5) (neg2 b2) (neg2 b1)

theorem d8916 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b45 : v 45 := u9x0 (d8915 v h) b20 b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b36 : v 36 := u5x1 h.g39.c5094 b20 b44 b52 b235
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b18 : v 18 := u5x0 h.g35.c4525 b34 b42 b50 b235
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b27 : v 27 := u12x6 (d8798 v h) b37 (neg2 b199) b235 b53 b51 b35 b21 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b1)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b240 : v 240 := u5x4 h.g36.c4606 b26 b34 b42 b50
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8917 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u8x0 (d8916 v h) b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b199 : v 199 := u5x3 h.g41.c5332 b21 b37 b45 b235
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b6 : v 6 := u5x0 h.g37.c4730 (neg2 b127) (neg2 b163) (neg2 b199) b230
  have b8 : v 8 := u5x0 h.g38.c4959 b122 b44 b52 b230
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d8918 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b20 : v 20 := u8x0 (d8916 v h) b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b45 : v 45 := u8x0 (d8917 v h) b37 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b163 : v 163 := u5x2 h.g41.c5320 b21 b37 b53 b235
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u5x0 h.g38.c4959 b122 b44 b52 b230
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d8919 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 45 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b37 : v 37 := u7x0 (d8918 v h) b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b127 : v 127 := u5x1 h.g40.c5284 b21 b45 b53 b235
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u5x0 h.g37.c4730 (neg2 b127) (neg2 b163) (neg2 b199) b230
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u4x2 (d7972 v h) b230 b3 b49
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : v 194 := u5x3 h.g39.c5007 b8 b36 b44 b230
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b26 : v 26 := u5x0 h.g36.c4588 b34 b168 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4826 b35 b168 b204 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8920 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 18 ∨ v 34 ∨ v 235 ∨ v 17 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  exact u4x4 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41) (neg2 b42)

theorem d8921 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 18 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : v 37 := u7x0 (d8918 v h) b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b52 : ¬ v 52 := u8x0 (d8920 v h) b18 b34 b235 b17 (neg2 b7) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b59 : v 59 := u10x4 (d8909 v h) b50 b18 b35 b34 b235 b17 (neg2 b5) (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d8922 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 43 ∨ v 51 ∨ v 52 ∨ v 36 ∨ v 35 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b6 : v 6 := u5x0 h.g37.c4771 b35 b43 b51 b59
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d8923 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 57 ∨ v 58 ∨ ¬ v 199 ∨ ¬ v 163 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8924 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 204 ∨ v 58 ∨ ¬ v 199 ∨ v 25 ∨ ¬ v 163 ∨ v 49 ∨ v 265 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b59 : v 59 := u6x0 (d8923 v h) b57 b58 (neg2 b199) (neg2 b163) b265
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8925 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u7x0 (d8918 v h) b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b52 : ¬ v 52 := u8x0 (d8920 v h) b18 b34 b235 b17 (neg2 b7) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u8x0 (d8921 v h) b18 b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b27 : v 27 := u9x8 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b58 : ¬ v 58 := u10x0 (d8922 v h) b43 b51 b52 b36 b35 b44 (neg2 b7) (neg2 b5) (neg2 b2)
  have b204 : v 204 := u5x3 h.g36.c4602 b26 b34 b42 b58
  have b57 : v 57 := u10x0 (d8924 v h) (neg2 b204) b58 (neg2 b199) b25 (neg2 b163) b49 b265 (neg2 b7) (neg2 b5)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b6 : v 6 := u5x0 h.g37.c4771 b35 b43 b51 b59
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d8926 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b37 : v 37 := u7x0 (d8918 v h) b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b18 : v 18 := u7x0 (d8925 v h) b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b45 : v 45 := u8x1 (d8919 v h) (neg2 b18) b44 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  exact u4x4 (d8017 v h) b17 b235 b41 b49

theorem d8927 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 90 ∨ v 53 ∨ v 52 ∨ v 50 ∨ v 51 ∨ v 45 ∨ v 42 ∨ v 235 ∨ ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b21 : v 21 := u5x0 h.g41.c5338 b37 b45 b53 b235
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b20 : ¬ v 20 := u4x2 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b21)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b163 : v 163 := u5x2 h.g39.c5076 b20 b36 b52 b235
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u5x5 h.g40.c5257 b10 b37 b45 b53 b230

theorem d8928 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u6x0 (d8842 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b235 : ¬ v 235 := u6x0 (d8905 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u6x0 (d8926 v h) (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b18 : v 18 := u13x0 (d8927 v h) b90 b53 b52 b50 b51 b45 b42 b235 (neg2 b9) (neg2 b7) (neg2 b5) (neg2 b2)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b37 : v 37 := u5x1 h.g41.c5338 b21 b45 b53 b235
  have b127 : v 127 := u5x1 h.g40.c5284 b21 b45 b53 b235
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b168 : ¬ v 168 := u5x2 h.g39.c5085 b20 b36 b52 b235
  have b163 : v 163 := u5x2 h.g39.c5076 b20 b36 b52 b235
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u5x0 h.g37.c4730 (neg2 b127) (neg2 b163) (neg2 b199) b230
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b158 : v 158 := u5x2 h.g39.c4995 b8 b36 b52 b230
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b26 : v 26 := u5x0 h.g36.c4588 b34 b168 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4832 b35 b168 b51 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8930 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 163 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  exact u2x2 (d8055 v h) b261 b262

theorem d8931 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 36 ∨ v 18 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c5015 b8 b36 b44 b52
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b199 : ¬ v 199 := u6x3 (d8923 v h) b59 b57 b58 (neg2 b163) b265
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u5x2 (d8903 v h) b18 b58 b199 b42
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d8932 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 50 ∨ v 36 ∨ v 18 ∨ v 17 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b163 : v 163 := u5x2 h.g35.c4507 b18 b34 b50 b235
  have b52 : ¬ v 52 := u8x0 (d8920 v h) b18 b34 b235 b17 (neg2 b7) (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c4997 b8 b36 b158 b52
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u6x6 (d8923 v h) b59 b57 b58 (neg2 b199) (neg2 b163) b265

theorem d8933 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 158 ∨ v 52 ∨ v 50 ∨ v 36 ∨ v 17 ∨ v 44 ∨ v 235 ∨ v 295 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b230 : v 230 := u5x4 h.g39.c5013 b8 b36 b44 b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b90 : v 90 := u9x4 (d8432 v h) (neg2 b230) b379 b295 b351 b50 b352 b296 b380
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8934 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 52 ∨ v 36 ∨ v 18 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u10x0 (d8931 v h) b36 b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b49 : v 49 := u12x0 (d8933 v h) (neg2 b158) b52 b50 b36 b17 b44 b235 b295 (neg2 b7) (neg2 b5) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u5x0 h.g37.c4739 (neg2 b127) b43 (neg2 b199) b230
  have b8 : v 8 := u5x0 h.g39.c5013 b36 b44 b52 b230
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d8935 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 90 ∨ v 51 ∨ v 41 ∨ v 52 ∨ v 33 ∨ v 50 ∨ v 36 ∨ v 18 ∨ v 265 ∨ v 44 ∨ v 235 ∨ v 295 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b8 : v 8 := u5x0 h.g39.c5013 b36 b44 b52 b230
  have b3 : v 3 := u5x0 h.g33.c4194 b33 b41 b194 b230
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d8936 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 58 ∨ ¬ v 199 ∨ v 52 ∨ v 36 ∨ v 265 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c5015 b8 b36 b44 b52
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  exact u6x6 (d8923 v h) b59 b57 b58 (neg2 b199) (neg2 b163) b265

theorem d8937 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 36 ∨ v 18 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u10x0 (d8931 v h) b36 b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u10x0 (d8932 v h) b50 b36 b18 b17 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b41 : ¬ v 41 := u11x0 (d8934 v h) b52 b36 b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b42 : v 42 := u15x0 (d8935 v h) b90 b51 b41 b52 b33 b50 b36 b18 b265 b44 b235 b295 (neg2 b7) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b58 : ¬ v 58 := u10x0 (d8922 v h) b43 b51 b52 b36 b35 b44 (neg2 b7) (neg2 b5) (neg2 b2)
  have b163 : ¬ v 163 := u10x0 (d8936 v h) b58 (neg2 b199) b52 b36 b265 b44 (neg2 b7) (neg2 b5) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : v 127 := u5x1 h.g35.c4453 b18 b163 b50 b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b8 : v 8 := u5x0 h.g39.c5013 b36 b44 b52 b230
  have b3 : v 3 := u5x0 h.g33.c4194 b33 b41 b194 b230
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d8938 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 18 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b50 : ¬ v 50 := u10x0 (d8931 v h) b36 b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u10x0 (d8932 v h) b50 b36 b18 b17 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b52 : v 52 := u10x0 (d8937 v h) b36 b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b194 : v 194 := u5x3 h.g39.c5007 b8 b36 b44 b230
  have b6 : v 6 := u5x0 h.g37.c4769 b35 b43 b51 b230
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : v 158 := u5x2 h.g33.c4128 b3 b122 b49 b230
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d8939 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 199 ∨ v 194 ∨ v 25 ∨ v 26 ∨ v 42 ∨ ¬ v 163 ∨ v 49 ∨ v 34 ∨ v 265 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b204 : v 204 := u5x3 h.g36.c4602 b26 b34 b42 b58
  have b57 : v 57 := u10x0 (d8924 v h) (neg2 b204) b58 (neg2 b199) b25 (neg2 b163) b49 b265 (neg2 b7) (neg2 b5)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b122 : v 122 := u5x1 h.g38.c4955 b8 b44 b194 b60
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8940 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 194 ∨ ¬ v 1 ∨ v 25 ∨ v 26 ∨ v 42 ∨ ¬ v 163 ∨ v 49 ∨ v 34 ∨ v 265 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u15x0 (d8939 v h) (neg2 b199) b194 b25 b26 b42 (neg2 b163) b49 b34 b265 b44 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8941 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 18 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u9x0 (d8938 v h) b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b52 : ¬ v 52 := u8x0 (d8920 v h) b18 b34 b235 b17 (neg2 b7) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b27 : v 27 := u9x8 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b194 : ¬ v 194 := u5x3 h.g35.c4522 b18 b34 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  exact u14x14 (d8940 v h) (neg2 b199) b194 (neg2 b1) b25 b26 b42 (neg2 b163) b49 b34 b265 b44 (neg2 b7) (neg2 b5) (neg2 b2)

theorem d8942 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b36 : v 36 := u9x0 (d8938 v h) b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b52 : ¬ v 52 := u8x0 (d8920 v h) b18 b34 b235 b17 (neg2 b7) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u9x0 (d8941 v h) b18 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g35.c4525 b18 b34 b50 b235
  have b163 : v 163 := u5x2 h.g35.c4507 b18 b34 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b59 : v 59 := u10x4 (d8909 v h) b50 b18 b35 b34 b235 b17 (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u5x1 h.g38.c4961 b8 b44 b52 b60
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  exact u5x5 h.g37.c4760 b6 b35 (neg2 b163) b51 b230

theorem d8943 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ ¬ v 194 ∨ v 230 ∨ v 43 ∨ v 42 ∨ v 8 ∨ v 50 ∨ v 51 ∨ v 49 ∨ ¬ v 199 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : v 6 := u5x0 h.g37.c4769 b35 b43 b51 b230
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u4x2 (d7972 v h) b230 b3 b49
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b26 : v 26 := u5x0 h.g36.c4606 b34 b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8944 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 367 ∨ v 339 ∨ v 311 ∨ v 51 ∨ v 20 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u5x5 h.g19.c2574 b51 b73 b74 b75 b76

theorem d8945 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 272 ∨ ¬ v 163 ∨ v 271 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d8946 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u8x0 (d8942 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b52 : v 52 := u5x3 h.g39.c5094 b20 b36 b44 b235
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : ¬ v 240 := u13x0 (d8944 v h) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b26 : ¬ v 26 := u7x0 (d8945 v h) b272 (neg2 b163) b271 (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : v 132 := u5x1 h.g36.c4546 b26 b42 b204 b240
  have b34 : v 34 := u5x1 h.g36.c4606 b26 b42 b50 b240
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  exact u5x5 h.g34.c4338 b25 b33 b168 b204 b240

theorem d8947 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 25 ∨ v 26 ∨ v 51 ∨ v 42 ∨ ¬ v 163 ∨ v 49 ∨ v 34 ∨ v 20 ∨ v 19 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 265 ∨ v 73 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b194 : v 194 := u14x1 (d8940 v h) (neg2 b199) (neg2 b1) b25 b26 b42 (neg2 b163) b49 b34 b265 b44 (neg2 b7) (neg2 b5) (neg2 b2)
  have b240 : ¬ v 240 := u13x0 (d8944 v h) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73
  exact u5x5 h.g36.c4603 b26 b34 b42 (neg2 b194) b240

theorem d8948 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 42 ∨ ¬ v 163 ∨ v 49 ∨ v 35 ∨ v 34 ∨ v 20 ∨ v 19 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 265 ∨ v 73 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b27 : v 27 := u9x8 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b35
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b199 : ¬ v 199 := u20x0 (d8947 v h) b25 b26 b51 b42 (neg2 b163) b49 b34 b20 b19 b365 b337 b309 b265 b73 b44 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8949 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 199 ∨ ¬ v 127 ∨ v 43 ∨ v 44 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b294 : ¬ v 294 := u3x0 h.g47.c6706 (neg2 b240) b44
  have b85 : v 85 := u9x8 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320
  exact u4x4 h.g47.c6710 (neg2 b85) b292 b293 b294

theorem d8950 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 50 ∨ v 132 ∨ ¬ v 127 ∨ v 43 ∨ v 42 ∨ v 35 ∨ v 44 ∨ v 292 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b240 : ¬ v 240 := u6x0 (d8949 v h) (neg2 b199) (neg2 b127) b43 b44 b292
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8951 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 293 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 320 ∨ v 348 ∨ v 376 ∨ v 44 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b322 : ¬ v 322 := u3x0 h.g50.c6938 (neg2 b240) b44
  have b294 : ¬ v 294 := u3x0 h.g47.c6706 (neg2 b240) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8952 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 49 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b36 : v 36 := u8x0 (d8946 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b18 : v 18 := u8x0 (d8942 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b132 : ¬ v 132 := u5x1 h.g39.c5067 b20 b44 b52 b235
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b51 : v 51 := u19x0 (d8948 v h) b52 b42 (neg2 b163) b49 b35 b34 b20 b19 b365 b337 b309 b265 b73 b44 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b199 : ¬ v 199 := u11x0 (d8950 v h) b50 b132 (neg2 b127) b43 b42 b35 b44 b292 (neg2 b5) (neg2 b2)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b25 : v 25 := u5x0 h.g34.c4290 b132 b168 b49 b240
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d8953 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 230 ∨ v 50 ∨ v 51 ∨ v 43 ∨ v 42 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 8 ∨ v 49 ∨ v 35 ∨ v 34 ∨ v 20 ∨ v 19 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 73 ∨ v 44 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b194 : ¬ v 194 := u14x2 (d8943 v h) b35 b34 b230 b43 b42 b8 b50 b51 b49 (neg2 b199) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : ¬ v 240 := u13x0 (d8944 v h) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73
  have b132 : ¬ v 132 := u5x1 h.g38.c4980 b8 b44 b194 b230
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8954 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u8x0 (d8946 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b18 : v 18 := u8x0 (d8942 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b52 : v 52 := u9x0 (d8952 v h) b49 b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u5x0 h.g37.c4769 b35 b43 b51 b230
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b199 : ¬ v 199 := u23x0 (d8953 v h) b230 b50 b51 b43 b42 b310 b366 b338 b8 b49 b35 b34 b20 b19 b365 b337 b309 b73 b44 (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u5x1 h.g39.c5034 b20 b44 b199 b235
  have b132 : ¬ v 132 := u5x1 h.g39.c5061 b20 b44 b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b122 : v 122 := u5x1 h.g38.c4956 b8 b44 (neg2 b204) b230
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b26 : v 26 := u5x0 h.g36.c4579 (neg2 b122) b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4850 b35 b43 b51 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8955 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 42 ∨ v 132 ∨ ¬ v 127 ∨ v 50 ∨ v 51 ∨ v 35 ∨ v 20 ∨ v 265 ∨ v 44 ∨ v 292 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b199 : ¬ v 199 := u11x0 (d8950 v h) b50 b132 (neg2 b127) b43 b42 b35 b44 b292 (neg2 b5) (neg2 b2)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4850 b35 b43 b51 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8956 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 199 ∨ v 42 ∨ v 132 ∨ v 50 ∨ v 51 ∨ v 35 ∨ v 20 ∨ v 19 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 73 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b240 : ¬ v 240 := u13x0 (d8944 v h) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4838 b35 (neg2 b163) (neg2 b199) b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8957 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 352 ∨ v 296 ∨ v 380 ∨ v 379 ∨ v 351 ∨ v 90 ∨ v 52 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b297 : ¬ v 297 := u3x0 h.g48.c6731 (neg2 b240) b52
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8958 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 52 ∨ v 50 ∨ v 51 ∨ v 35 ∨ v 20 ∨ v 19 ∨ v 17 ∨ v 44 ∨ v 235 ∨ v 136 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b132 : ¬ v 132 := u5x1 h.g39.c5067 b20 b44 b52 b235
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b43 : v 43 := u13x0 (d8955 v h) b42 b132 (neg2 b127) b50 b51 b35 b20 b265 b44 b292 (neg2 b5) (neg2 b2)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b163 : ¬ v 163 := u15x0 (d8956 v h) (neg2 b199) b42 b132 b50 b51 b35 b20 b19 b365 b337 b309 b73 (neg2 b5) (neg2 b2)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b240 : ¬ v 240 := u9x0 (d8957 v h) b352 b296 b380 b379 b351 b90 b52 b295
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b25 : v 25 := u4x1 (d8038 v h) b204 b41 b240
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d8959 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b18 : v 18 := u8x0 (d8942 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b36 : v 36 := u8x0 (d8946 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b49 : v 49 := u8x0 (d8954 v h) b17 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b42 : v 42 := u14x0 (d8958 v h) b52 b50 b51 b35 b20 b19 b17 b44 b235 b136 (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b240 : ¬ v 240 := u6x0 (d8949 v h) (neg2 b199) (neg2 b127) b43 b44 b292
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b168 : v 168 := u5x2 h.g36.c4588 b26 b34 b50 b240
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d8960 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 199 ∨ v 42 ∨ ¬ v 50 ∨ v 35 ∨ v 132 ∨ ¬ v 127 ∨ v 20 ∨ v 18 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b240 : ¬ v 240 := u6x0 (d8949 v h) (neg2 b199) (neg2 b127) b43 b44 b292
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b204 : v 204 := u5x3 h.g36.c4546 b26 b132 b42 b240
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b230 : v 230 := u5x4 h.g37.c4769 b6 b35 b43 b51
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b294 : ¬ v 294 := u3x0 h.g47.c6704 (neg2 b230) b42
  have b322 : ¬ v 322 := u3x0 h.g50.c6936 (neg2 b230) b42
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d8961 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 26 ∨ v 41 ∨ ¬ v 199 ∨ v 42 ∨ v 49 ∨ v 35 ∨ v 132 ∨ v 20 ∨ v 18 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b204 : v 204 := u5x3 h.g36.c4546 b26 b132 b42 b240
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b163 : ¬ v 163 := u5x2 h.g38.c4838 b27 b35 (neg2 b199) b240
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d8055 v h) b261 b262

theorem d8963 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 240 ∨ v 41 ∨ v 44 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  exact u10x10 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b44 b292

theorem d8964 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 41 ∨ ¬ v 199 ∨ v 42 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 49 ∨ v 51 ∨ v 35 ∨ v 34 ∨ v 132 ∨ v 52 ∨ v 20 ∨ v 18 ∨ v 44 ∨ v 292 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b240 : v 240 := u12x0 (d8961 v h) b26 b41 (neg2 b199) b42 b49 b35 b132 b20 b18 (neg2 b5) (neg2 b1)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  have b58 : v 58 := u5x4 h.g36.c4602 b26 b34 b42 b204
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b27 : v 27 := u5x0 h.g37.c4780 b132 b168 b51 b59
  have b25 : v 25 := u4x1 (d8040 v h) b204 b41 b57
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d8965 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 50 ∨ v 52 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : v 17 := u7x0 (d8959 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b323 : ¬ v 323 := u3x0 h.g50.c6946 (neg2 b127) b51
  have b36 : v 36 := u5x1 h.g39.c5094 b20 b44 b52 b235
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b132 : ¬ v 132 := u5x1 h.g39.c5067 b20 b44 b52 b235
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b43 : v 43 := u14x0 (d8960 v h) (neg2 b199) b42 (neg2 b50) b35 b132 (neg2 b127) b20 b18 b44 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b26 : v 26 := u20x0 (d8964 v h) b41 (neg2 b199) b42 b379 b351 b323 b49 b51 b35 b34 b132 b52 b20 b18 b44 b292 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b240 : v 240 := u5x4 h.g34.c4308 b25 b132 b41 b49
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  exact u5x5 h.g37.c4774 b27 b132 b168 b204 b59

theorem d8966 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 41 ∨ v 43 ∨ v 49 ∨ v 35 ∨ ¬ v 127 ∨ v 44 ∨ v 292 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b240 : ¬ v 240 := u6x0 (d8949 v h) (neg2 b199) (neg2 b127) b43 b44 b292
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d8967 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 127 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : v 6 := u3x2 h.g45.c6432 (neg2 b261) (neg2 b127)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d8968 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u7x0 (d8959 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b36 : v 36 := u5x1 h.g39.c5094 b20 b44 b52 b235
  have b127 : v 127 := u5x1 h.g39.c5040 b20 b44 b52 b235
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b42 : v 42 := u9x0 (d8965 v h) (neg2 b50) b52 b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  exact u10x10 (d8966 v h) (neg2 b199) b41 b43 b49 b35 (neg2 b127) b44 b292 (neg2 b5) (neg2 b1)

theorem d8969 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 271 ∨ ¬ v 199 ∨ v 35 ∨ ¬ v 127 ∨ v 44 ∨ v 292 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b240 : ¬ v 240 := u6x0 (d8949 v h) (neg2 b199) (neg2 b127) b43 b44 b292
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b27 : v 27 := u5x0 h.g38.c4847 b35 b43 (neg2 b199) b240
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d8970 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 270 ∨ v 41 ∨ v 271 ∨ ¬ v 127 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  exact u3x3 h.g45.c6499 (neg2 b269) (neg2 b127) b27

theorem d8971 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 367 ∨ v 339 ∨ v 311 ∨ v 283 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 51 ∨ v 20 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b73 : v 73 := u13x12 (d8944 v h) (neg2 b240) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d8972 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : v 52 := u7x0 (d8968 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b17 : v 17 := u7x0 (d8959 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b43 : v 43 := u10x0 (d8969 v h) b271 (neg2 b199) b35 (neg2 b127) b44 b292 (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b240 : ¬ v 240 := u15x0 (d8971 v h) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b270 : v 270 := u8x1 (d8970 v h) b240 b41 b271 (neg2 b127) b49 (neg2 b5) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  exact u3x3 h.g45.c6506 (neg2 b270) (neg2 b158) b26

theorem d8973 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 41 ∨ v 43 ∨ v 50 ∨ v 51 ∨ v 20 ∨ v 18 ∨ v 44 ∨ v 235 ∨ v 292 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b204 : ¬ v 204 := u5x3 h.g39.c5091 b20 b36 b44 b235
  have b199 : v 199 := u5x3 h.g39.c5088 b20 b36 b44 b235
  have b25 : v 25 := u7x5 (d8838 v h) b36 b43 b41 b44 b235 b20
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b127 : ¬ v 127 := u5x1 h.g38.c4823 b27 b43 b51 b240
  have b132 : v 132 := u5x1 h.g37.c4790 b27 b43 b204 b240
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b163 : v 163 := u5x2 h.g35.c4453 b18 b127 b50 b235
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  exact u3x3 h.g45.c6433 (neg2 b261) (neg2 b132) b8

theorem d8974 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b17 : v 17 := u7x0 (d8959 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b52 : v 52 := u7x0 (d8968 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b42 : v 42 := u7x0 (d8972 v h) b44 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b36 : v 36 := u13x0 (d8973 v h) b41 b43 b50 b51 b20 b18 b44 b235 b292 (neg2 b7) (neg2 b5) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b163 : v 163 := u5x2 h.g35.c4507 b18 b34 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4516 b18 b34 b50 b235
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b26 : v 26 := u5x0 h.g36.c4562 (neg2 b122) b168 b50 (neg2 b230)
  exact u7x7 (d8945 v h) (neg2 b26) b272 (neg2 b163) b271 (neg2 b5) (neg2 b2) (neg2 b1)

theorem d8976 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 265 ∨ ¬ v 199 ∨ v 8 ∨ ¬ v 163 ∨ v 20 ∨ v 18 ∨ v 52 ∨ v 49 ∨ v 51 ∨ v 42 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b35 : v 35 := u9x7 (d8799 v h) (neg2 b163) b379 b351 b323 b89 b52 b51 b27
  have b132 : v 132 := u5x1 h.g37.c4784 b27 (neg2 b163) (neg2 b199) b240
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b204 : v 204 := u5x3 h.g36.c4600 b26 b34 b42 b240
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d8977 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 296 ∨ v 352 ∨ v 380 ∨ v 324 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 52 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b90 : v 90 := u9x6 (d8957 v h) (neg2 b240) b352 b296 b380 b379 b351 b52 b295
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8978 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 50 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u6x0 (d8974 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b240 : ¬ v 240 := u10x0 (d8977 v h) b296 b352 b380 b324 b379 b351 b323 b52 b295
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b127 : ¬ v 127 := u5x1 h.g37.c4814 b27 (neg2 b163) b51 b240
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  exact u15x15 (d8976 v h) b240 b265 (neg2 b199) b8 (neg2 b163) b20 b18 b52 b49 b51 b42 b41 (neg2 b5) (neg2 b2) (neg2 b1)

theorem d8979 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u6x0 (d8974 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b163 : ¬ v 163 := u7x0 (d8978 v h) (neg2 b50) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u5x1 h.g39.c5022 b20 b163 b52 b235
  have b36 : v 36 := u5x1 h.g39.c5076 b20 b163 b52 b235
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b199 : v 199 := u5x3 h.g35.c4519 b18 b34 b42 b235
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b240 : ¬ v 240 := u15x0 (d8971 v h) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d8980 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u6x0 (d8979 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u6x0 (d8974 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b6 : v 6 := u5x0 h.g37.c4769 b35 b43 b51 b230
  have b3 : v 3 := u5x0 h.g33.c4194 b33 b41 b194 b230
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d8981 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 52 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u6x0 (d8980 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u6x0 (d8979 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u6x0 (d8974 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u5x2 h.g39.c5076 b20 b36 b52 b235
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b90 : v 90 := u9x4 (d8432 v h) (neg2 b230) b379 b295 b351 b50 b352 b296 b380
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8982 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 36 ∨ v 51 ∨ v 52 ∨ v 20 ∨ v 50 ∨ v 42 ∨ v 43 ∨ v 235 ∨ v 295 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b163 : v 163 := u5x2 h.g39.c5076 b20 b36 b52 b235
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b168 : ¬ v 168 := u5x2 h.g39.c5085 b20 b36 b52 b235
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b323 : ¬ v 323 := u3x0 h.g50.c6946 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b240 : ¬ v 240 := u10x0 (d8977 v h) b296 b352 b380 b324 b379 b351 b323 b52 b295
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b132 : v 132 := u5x1 h.g36.c4552 b26 b42 b50 b240
  have b204 : v 204 := u4x2 (d8020 v h) b240 b168 b25
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d8984 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 272 ∨ ¬ v 199 ∨ ¬ v 163 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b271 : v 271 := u7x3 (d8945 v h) (neg2 b26) b272 (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u3x3 h.g45.c6515 (neg2 b271) (neg2 b199) b27

theorem d8985 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 51 ∨ v 52 ∨ v 20 ∨ v 50 ∨ v 42 ∨ v 43 ∨ v 41 ∨ v 235 ∨ v 136 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b168 : ¬ v 168 := u5x2 h.g39.c5085 b20 b36 b52 b235
  have b163 : v 163 := u5x2 h.g39.c5076 b20 b36 b52 b235
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b18 : v 18 := u13x0 (d8982 v h) b36 b51 b52 b20 b50 b42 b43 b235 b295 (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b240 : ¬ v 240 := u15x0 (d8971 v h) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b26 : ¬ v 26 := u7x0 (d8984 v h) b272 (neg2 b199) (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u5x1 h.g36.c4579 b26 b42 b50 b240
  have b132 : v 132 := u5x1 h.g36.c4552 b26 b42 b50 b240
  have b34 : v 34 := u5x1 h.g36.c4588 b26 b168 b50 b240
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b27 : v 27 := u5x0 h.g38.c4850 b35 b43 b51 b240
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b194 : v 194 := u5x3 h.g33.c4194 b3 b33 b41 b230
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u3x3 h.g45.c6514 (neg2 b271) (neg2 b194) b26

theorem d8986 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 35 ∨ v 34 ∨ v 51 ∨ v 50 ∨ v 42 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : v 26 := u5x0 h.g36.c4606 b34 b42 b50 b240
  have b27 : v 27 := u5x0 h.g38.c4850 b35 b43 b51 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8987 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 240 ∨ v 90 ∨ v 51 ∨ v 52 ∨ v 50 ∨ v 295 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  exact u9x9 (d8957 v h) (neg2 b240) b352 b296 b380 b379 b351 b90 b52 b295

theorem d8988 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u6x0 (d8980 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u6x0 (d8979 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u6x0 (d8974 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b49 : v 49 := u7x0 (d8981 v h) b52 b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b36 : v 36 := u13x0 (d8985 v h) b51 b52 b20 b50 b42 b43 b41 b235 b136 (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b18 : v 18 := u5x0 h.g35.c4525 b34 b42 b50 b235
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b240 : v 240 := u9x0 (d8986 v h) b35 b34 b51 b50 b42 b43 (neg2 b5) (neg2 b2)
  have b127 : ¬ v 127 := u9x0 (d8987 v h) (neg2 b240) b90 b51 b52 b50 b295 (neg2 b5) (neg2 b1)
  have b163 : v 163 := u5x2 h.g39.c5022 b20 b127 b52 b235
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u15x15 (d8971 v h) (neg2 b240) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281

theorem d8989 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 35 ∨ v 51 ∨ v 49 ∨ v 43 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : v 27 := u5x0 h.g38.c4850 b35 b43 b51 b240
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d8990 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 240 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 19 ∨ v 51 ∨ v 20 ∨ v 281 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u13x13 (d8944 v h) (neg2 b240) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73

theorem d8991 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b44 : v 44 := u6x0 (d8974 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b50 : ¬ v 50 := u6x0 (d8979 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d8980 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u6x0 (d8988 v h) b235 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b240 : v 240 := u8x0 (d8989 v h) b35 b51 b49 b43 b41 (neg2 b5) (neg2 b1)
  have b199 : ¬ v 199 := u13x0 (d8990 v h) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b19 b51 b20 b281
  have b163 : v 163 := u5x2 h.g39.c5070 b20 b36 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b90 : v 90 := u9x4 (d8432 v h) (neg2 b230) b379 b295 b351 b50 b352 b296 b380
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8992 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 41 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b35 : v 35 := u8x1 (d8851 v h) (neg2 b50) b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : v 132 := u5x1 h.g37.c4779 b27 b168 b51 (neg2 b235)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b320 : ¬ v 320 := u3x0 h.g50.c6922 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b204 : v 204 := u5x3 h.g36.c4582 b26 b34 b168 b240
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8993 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 265 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d8994 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 376 ∨ v 320 ∨ v 348 ∨ ¬ v 240 ∨ v 44 ∨ v 43 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  exact u10x10 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b44 b292

theorem d8995 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b240 : v 240 := u7x0 (d8992 v h) (neg2 b41) (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : v 122 := u5x1 h.g38.c4960 b8 b44 b52 (neg2 b240)
  have b36 : v 36 := u5x1 h.g39.c5014 b8 b44 b52 (neg2 b240)
  have b132 : ¬ v 132 := u5x1 h.g38.c4987 b8 b44 b52 (neg2 b240)
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b199 : ¬ v 199 := u8x0 (d8994 v h) b376 b320 b348 (neg2 b240) b44 b43 b292
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  exact u5x5 h.g35.c4521 b18 b34 b42 b199 b58

theorem d8996 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 42 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b240 : v 240 := u7x0 (d8992 v h) (neg2 b41) (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u8x0 (d8995 v h) (neg2 b41) b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u5x1 h.g39.c5068 b20 b44 b52 (neg2 b240)
  have b127 : v 127 := u5x1 h.g39.c5041 b20 b44 b52 (neg2 b240)
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  have b6 : v 6 := u5x0 h.g37.c4743 (neg2 b127) b43 b51 (neg2 b235)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b122 : v 122 := u5x1 h.g38.c4960 b8 b44 b52 (neg2 b240)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : v 204 := u5x3 h.g36.c4566 b26 (neg2 b122) (neg2 b158) b58
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  exact u10x10 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b44 b292

theorem d8997 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 44 ∨ v 42 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u7x0 (d8996 v h) b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b35 : v 35 := u8x1 (d8851 v h) (neg2 b50) b27 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u5x1 h.g37.c4806 b27 b168 b51 (neg2 b235)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b194 : ¬ v 194 := u5x3 h.g36.c4603 b26 b34 b42 b240
  have b204 : v 204 := u5x3 h.g36.c4582 b26 b34 b168 b240
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b230 : v 230 := u5x4 h.g39.c5007 b8 b36 b44 b194
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b322 : ¬ v 322 := u3x0 h.g50.c6936 (neg2 b230) b42
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8998 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 44 ∨ v 42 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b41 : ¬ v 41 := u7x0 (d8996 v h) b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u8x0 (d8997 v h) b44 b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b132 : ¬ v 132 := u5x1 h.g38.c4987 b8 b44 b52 (neg2 b240)
  have b26 : v 26 := u5x0 h.g36.c4548 b132 b42 b204 b58
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d8999 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 42 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u7x0 (d8996 v h) b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b240 : v 240 := u8x0 (d8997 v h) b44 b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b17 : v 17 := u8x0 (d8998 v h) b44 b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b36 : v 36 := u5x1 h.g39.c5095 b20 b44 b52 (neg2 b240)
  have b132 : ¬ v 132 := u5x1 h.g39.c5068 b20 b44 b52 (neg2 b240)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b199 : ¬ v 199 := u20x2 (d8964 v h) b26 b41 b42 b379 b351 b323 b49 b51 b35 b34 b132 b52 b20 b18 b44 b292 (neg2 b5) (neg2 b2) (neg2 b1)
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d9000 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 381 ∨ v 325 ∨ v 353 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9001 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b41 : ¬ v 41 := u7x0 (d8996 v h) b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b44 : v 44 := u7x0 (d8999 v h) b42 (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b27 : v 27 := u5x0 h.g38.c4824 (neg2 b127) b43 b51 (neg2 b235)
  have b6 : v 6 := u5x0 h.g37.c4743 (neg2 b127) b43 b51 (neg2 b235)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b36 : v 36 := u5x1 h.g39.c5071 b20 b163 b199 (neg2 b240)
  have b34 : v 34 := u5x1 h.g35.c4520 b18 b42 b199 (neg2 b230)
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d9002 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b42 : v 42 := u6x0 (d9001 v h) (neg2 b50) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b27 : v 27 := u5x0 h.g38.c4824 (neg2 b127) b43 b51 (neg2 b235)
  have b6 : v 6 := u5x0 h.g37.c4743 (neg2 b127) b43 b51 (neg2 b235)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  exact u5x5 h.g38.c4960 b8 b122 b44 b52 (neg2 b240)

theorem d9003 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 51 ∨ v 240 ∨ v 49 ∨ v 43 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4851 b27 b43 b51 (neg2 b235)
  have b34 : v 34 := u5x1 h.g36.c4588 b26 b168 b50 b240
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d9004 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 168 ∨ v 266 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : ¬ v 262 := u3x0 h.g45.c6441 (neg2 b168) b8
  exact u2x2 (d7541 v h) (neg2 b267) b262

theorem d9005 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 240 ∨ v 49 ∨ v 43 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b168 : v 168 := u9x0 (d9003 v h) b51 b240 b49 b43 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u7x0 (d9004 v h) (neg2 b168) b266 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b6 : v 6 := u5x0 h.g37.c4743 (neg2 b127) b43 b51 (neg2 b235)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u3x3 h.g45.c6441 (neg2 b262) (neg2 b168) b8

theorem d9006 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 20 ∨ v 240 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b51 : v 51 := u8x0 (d9005 v h) b240 b49 b43 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4526 b18 b34 b42 b50
  have b26 : v 26 := u5x0 h.g36.c4606 b34 b42 b50 b240
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b132 : ¬ v 132 := u5x1 h.g38.c4986 b8 b44 b52 b230
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b204 : v 204 := u5x3 h.g37.c4791 b27 b132 b43 (neg2 b235)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9007 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 240 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b51 : v 51 := u8x0 (d9005 v h) b240 b49 b43 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u9x0 (d9006 v h) (neg2 b20) b240 b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b230 : v 230 := u5x4 h.g39.c5013 b8 b36 b44 b52
  have b60 : v 60 := u5x4 h.g39.c5015 b8 b36 b44 b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7193 (neg2 b230) b50
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  exact u8x8 (d8853 v h) b42 b58 b50 b18 b272 b26 b27 b265

theorem d9008 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 240 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u8x0 (d9007 v h) b240 b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u7x0 (d9004 v h) (neg2 b168) b266 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b204 : v 204 := u5x3 h.g37.c4817 b27 (neg2 b127) b43 b240
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d9009 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b51 : v 51 := u8x0 (d9005 v h) b240 b49 b43 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b20 : ¬ v 20 := u8x0 (d9007 v h) b240 b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u8x0 (d9008 v h) b240 b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u5x1 h.g36.c4579 b26 b42 b50 b240
  have b132 : v 132 := u5x1 h.g36.c4552 b26 b42 b50 b240
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b230 : v 230 := u5x4 h.g38.c4959 b8 b122 b44 b52
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b90 : v 90 := u9x4 (d8432 v h) (neg2 b230) b379 b295 b351 b50 b352 b296 b380
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d9010 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 163 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b122 : ¬ v 122 := u5x1 h.g35.c4500 b18 b42 b50 b58
  exact u5x5 h.g38.c4955 b8 b122 b44 b194 b60

theorem d9011 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 20 ∨ v 325 ∨ v 51 ∨ ¬ v 240 ∨ v 323 ∨ v 44 ∨ v 50 ∨ v 295 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : v 127 := u5x1 h.g39.c5041 b20 b44 b52 (neg2 b240)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b90 : v 90 := u9x2 (d8987 v h) (neg2 b127) (neg2 b240) b51 b52 b50 b295 (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  exact u3x3 h.g50.c6953 (neg2 b324) (neg2 b158) b50

theorem d9013 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 266 ∨ v 51 ∨ v 43 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u7x0 (d9004 v h) (neg2 b168) b266 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b6 : v 6 := u5x0 h.g37.c4743 (neg2 b127) b43 b51 (neg2 b235)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u3x3 h.g45.c6441 (neg2 b262) (neg2 b168) b8

theorem d9014 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 20 ∨ ¬ v 240 ∨ v 44 ∨ v 43 ∨ v 292 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b320 : ¬ v 320 := u3x0 h.g50.c6922 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b199 : v 199 := u5x3 h.g39.c5062 b20 (neg2 b132) b44 (neg2 b240)
  exact u8x8 (d8994 v h) (neg2 b199) b376 b320 b348 (neg2 b240) b44 b43 b292

theorem d9015 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u7x0 (d9009 v h) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b20 : ¬ v 20 := u8x0 (d9010 v h) b163 b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u8x0 (d9013 v h) b266 b51 b43 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u6x0 (d9014 v h) b20 (neg2 b240) b44 b43 b292
  have b27 : v 27 := u5x0 h.g37.c4797 b132 b43 b51 (neg2 b235)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b58 : v 58 := u5x4 h.g36.c4554 b26 b132 b42 b50
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  exact u4x4 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57) (neg2 b58)

theorem d9016 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u7x0 (d9009 v h) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u7x0 (d9015 v h) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b163 : v 163 := u8x1 (d9010 v h) (neg2 b20) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b122 : v 122 := u5x1 h.g38.c4960 b8 b44 b52 (neg2 b240)
  have b132 : ¬ v 132 := u5x1 h.g38.c4987 b8 b44 b52 (neg2 b240)
  have b36 : v 36 := u5x1 h.g39.c5014 b8 b44 b52 (neg2 b240)
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b58 : v 58 := u5x4 h.g35.c4500 b18 (neg2 b122) b42 b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4499 b18 (neg2 b122) b42 b50
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b199 : ¬ v 199 := u8x0 (d8994 v h) b376 b320 b348 (neg2 b240) b44 b43 b292
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b6 : v 6 := u5x0 h.g37.c4746 b35 b158 b194 (neg2 b235)
  have b3 : v 3 := u4x1 (d7972 v h) b230 b158 b49
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d9017 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b240 : v 240 := u7x0 (d9009 v h) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u7x0 (d9015 v h) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b20 : ¬ v 20 := u7x0 (d9016 v h) b49 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u5x1 h.g39.c5041 b20 b44 b52 (neg2 b240)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9018 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 379 ∨ v 351 ∨ v 90 ∨ v 381 ∨ v 297 ∨ v 353 ∨ v 51 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9019 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 351 ∨ v 17 ∨ v 381 ∨ v 297 ∨ v 353 ∨ v 51 ∨ v 50 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b163 : ¬ v 163 := u9x0 (d9018 v h) b379 b351 b90 b381 b297 b353 b51 b295
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9020 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 8 ∨ v 18 ∨ v 52 ∨ v 51 ∨ v 44 ∨ v 42 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u3x1 h.g55.c7410 (neg2 b379) b51
  have b122 : ¬ v 122 := u3x1 h.g55.c7409 (neg2 b379) b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4472 b18 b127 b42 b50
  exact u5x5 h.g38.c4959 b8 b122 b44 b52 b230

theorem d9021 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u6x0 (d9017 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u8x0 (d9020 v h) b8 b18 b52 b51 b44 b42 b50
  have b351 : v 351 := u9x1 (d9019 v h) b379 b17 b381 b297 b353 b51 b50 b295
  have b127 : ¬ v 127 := u3x1 h.g53.c7178 (neg2 b351) b51
  have b122 : ¬ v 122 := u3x1 h.g53.c7177 (neg2 b351) b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4472 b18 b127 b42 b50
  exact u5x5 h.g38.c4959 b8 b122 b44 b52 b230

theorem d9022 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 18 ∨ v 51 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u3x0 h.g22.c3108 (neg2 b90) b50
  have b105 : v 105 := u4x3 (d8328 v h) (neg2 b90) b50 b51
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  exact u3x3 h.g22.c3096 (neg2 b101) (neg2 b73) b18

theorem d9023 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 379 ∨ v 351 ∨ v 240 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b49 : v 49 := u6x0 (d9017 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u9x2 (d9019 v h) b379 b351 b381 b297 b353 b51 b50 b295
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b163 : ¬ v 163 := u9x0 (d9018 v h) b379 b351 b90 b381 b297 b353 b51 b295
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b168 : ¬ v 168 := u8x0 (d9013 v h) b266 b51 b43 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d9021 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b230 : v 230 := u5x4 h.g38.c4986 b8 (neg2 b132) b44 b52
  exact u9x9 (d8432 v h) (neg2 b230) b379 b295 b351 b90 b50 b352 b296 b380

theorem d9024 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 240 ∨ v 20 ∨ v 51 ∨ v 43 ∨ v 42 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b27 : v 27 := u5x0 h.g38.c4824 (neg2 b127) b43 b51 (neg2 b235)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d9025 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 240 ∨ v 51 ∨ v 43 ∨ v 42 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u5x0 h.g37.c4797 b132 b43 b51 (neg2 b235)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d9026 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u6x0 (d9021 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u6x0 (d9017 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u10x0 (d9024 v h) b240 b20 b51 b43 b42 b50 (neg2 b235) (neg2 b5) (neg2 b2)
  have b132 : v 132 := u9x0 (d9025 v h) b240 b51 b43 b42 b50 (neg2 b235) (neg2 b5) (neg2 b2)
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  exact u9x9 (d9023 v h) b265 b379 b351 b240 (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)

theorem d9027 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b49 : v 49 := u6x0 (d9017 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b20 : ¬ v 20 := u6x0 (d9021 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u6x0 (d9026 v h) (neg2 b41) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u5x1 h.g39.c5041 b20 b44 b52 (neg2 b240)
  have b323 : v 323 := u11x5 (d9011 v h) b52 b20 b325 b51 (neg2 b240) b44 b50 b295 (neg2 b5) (neg2 b1)
  exact u3x3 h.g50.c6946 (neg2 b323) (neg2 b127) b51

theorem d9029 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 90 ∨ v 381 ∨ v 353 ∨ v 49 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9030 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 49 ∨ v 50 ∨ ¬ v 235 ∨ v 295 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b17 : v 17 := u9x2 (d9019 v h) b379 b351 b381 b297 b353 b51 b50 b295
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b158 : ¬ v 158 := u6x0 (d9029 v h) b90 b381 b353 b49 b50
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u3x3 h.g45.c6465 (neg2 b265) (neg2 b122) b18

theorem d9031 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 20 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b42 : v 42 := u8x0 (d8853 v h) b58 b50 b18 b272 b26 b27 b265
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b132 : ¬ v 132 := u5x1 h.g38.c4988 b8 b44 b52 b60
  have b122 : v 122 := u5x1 h.g38.c4961 b8 b44 b52 b60
  have b168 : v 168 := u5x2 h.g35.c4534 b26 b132 b50 b240
  have b204 : v 204 := u5x3 h.g37.c4791 b27 b132 b43 (neg2 b235)
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b299 : ¬ v 299 := u3x0 h.g48.c6748 (neg2 b168) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b231 : v 231 := u10x9 (d7814 v h) (neg2 b122) b58 (neg2 b235) b356 b328 b384 b383 b355 b327
  exact u2x2 h.g31.c3955 (neg2 b231) b93

theorem d9032 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 240 ∨ v 52 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 50 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9033 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b240 : v 240 := u7x0 (d9031 v h) (neg2 b20) b49 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b158 : ¬ v 158 := u8x0 (d9032 v h) (neg2 b240) b52 b379 b351 b323 b50 b295
  have b36 : v 36 := u5x1 h.g39.c4996 b8 b158 b52 (neg2 b240)
  have b122 : v 122 := u5x1 h.g38.c4942 b8 b158 b52 (neg2 b240)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b42 : v 42 := u5x2 h.g35.c4500 b18 (neg2 b122) b50 b58
  have b26 : v 26 := u5x0 h.g36.c4563 (neg2 b122) b168 b50 b58
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  exact u5x5 h.g38.c4827 b27 b35 b168 b204 (neg2 b235)

theorem d9034 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 8 ∨ v 344 ∨ v 316 ∨ v 288 ∨ v 372 ∨ v 28 ∨ v 26 ∨ v 27 ∨ v 240 ∨ v 20 ∨ v 50 ∨ v 285 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u5x1 h.g36.c4579 b26 b42 b50 b240
  have b34 : v 34 := u5x1 h.g36.c4606 b26 b42 b50 b240
  have b132 : v 132 := u5x1 h.g36.c4552 b26 b42 b50 b240
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b313 : ¬ v 313 := u3x0 h.g49.c6864 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b204 : v 204 := u5x3 h.g38.c4826 b27 b35 b168 b240
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g13.c1436 b20 b77 b78 b79 b80

theorem d9035 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 28 ∨ v 26 ∨ v 27 ∨ v 240 ∨ v 20 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b8 : ¬ v 8 := u6x0 (d8993 v h) b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : v 42 := u15x0 (d9034 v h) b8 b344 b316 b288 b372 b28 b26 b27 b240 b20 b50 b285 (neg2 b5) (neg2 b2)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b122 : ¬ v 122 := u5x1 h.g36.c4561 b26 b168 b50 b240
  have b34 : v 34 := u5x1 h.g36.c4588 b26 b168 b50 b240
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b17 : v 17 := u10x5 (d8867 v h) (neg2 b42) b20 b36 b44 (neg2 b235) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d9036 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u6x0 (d9033 v h) b49 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b265 : v 265 := u10x0 (d9035 v h) b28 b26 b27 b240 b20 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b158 : ¬ v 158 := u5x2 h.g36.c4543 b26 b132 b50 b240
  have b262 : v 262 := u2x1 (d8055 v h) b261
  exact u2x2 h.g45.c6438 (neg2 b262) b158

theorem d9037 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b20 : ¬ v 20 := u6x0 (d9033 v h) b49 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u6x0 (d9036 v h) b49 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u8x0 (d9032 v h) (neg2 b240) b52 b379 b351 b323 b50 b295
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b44 : v 44 := u5x2 h.g39.c5041 b20 b127 b52 (neg2 b240)
  have b163 : v 163 := u5x2 h.g39.c5023 b20 b127 b52 (neg2 b240)
  have b36 : v 36 := u5x1 h.g39.c4996 b8 b158 b52 (neg2 b240)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b194 : v 194 := u5x3 h.g37.c4755 b6 b35 (neg2 b163) (neg2 b235)
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b321 : ¬ v 321 := u3x0 h.g50.c6928 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d9040 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 17 ∨ v 381 ∨ v 297 ∨ v 353 ∨ v 51 ∨ v 50 ∨ v 295 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  exact u9x9 (d9019 v h) b379 b351 b17 b381 b297 b353 b51 b50 b295

theorem d9041 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b122 : ¬ v 122 := u8x0 (d9040 v h) b17 b381 b297 b353 b51 b50 b295
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g19.c2574 b51 b73 b74 b75 b76

theorem d9042 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 351 ∨ v 42 ∨ v 240 ∨ v 265 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b20 : ¬ v 20 := u5x0 (d9041 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b17 : v 17 := u9x2 (d9019 v h) b379 b351 b381 b297 b353 b51 b50 b295
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b163 : ¬ v 163 := u9x0 (d9018 v h) b379 b351 b90 b381 b297 b353 b51 b295
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b168 : ¬ v 168 := u7x1 (d9004 v h) b265 b266 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b25 : v 25 := u4x1 (d8038 v h) b204 b41 b240
  have b60 : v 60 := u5x4 h.g39.c5051 b20 (neg2 b132) b163 b52
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u8x8 (d8853 v h) b42 b58 b50 b18 b272 b26 b27 b265

theorem d9043 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 42 ∨ v 240 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b148 : v 148 := u2x1 h.g55.c7407 (neg2 b379)
  have b132 : ¬ v 132 := u3x1 h.g55.c7411 (neg2 b379) b52
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b43 : v 43 := u9x3 (d9025 v h) b132 b240 b51 b42 b50 (neg2 b235) (neg2 b5) (neg2 b2)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

theorem d9044 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 240 ∨ v 265 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u7x0 (d9043 v h) b42 b240 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b351 : v 351 := u9x1 (d9042 v h) b379 b42 b240 b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b144 : v 144 := u2x1 h.g53.c7175 (neg2 b351)
  have b132 : ¬ v 132 := u3x1 h.g53.c7179 (neg2 b351) b52
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b43 : v 43 := u9x3 (d9025 v h) b132 b240 b51 b42 b50 (neg2 b235) (neg2 b5) (neg2 b2)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  exact u5x5 h.g43.c6015 b31 b132 b47 b55 b240

theorem d9045 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 351 ∨ ¬ v 163 ∨ v 381 ∨ v 297 ∨ v 353 ∨ v 51 ∨ v 50 ∨ v 295 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : v 90 := u9x3 (d9018 v h) (neg2 b163) b379 b351 b381 b297 b353 b51 b295
  have b17 : v 17 := u9x2 (d9019 v h) b379 b351 b381 b297 b353 b51 b50 b295
  have b18 : v 18 := u4x1 (d9022 v h) (neg2 b90) b51 b50
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d9046 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 168 ∨ v 43 ∨ v 240 ∨ v 51 ∨ v 50 ∨ ¬ v 235 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u5x0 h.g37.c4797 b132 b43 b51 (neg2 b235)
  have b26 : v 26 := u5x0 h.g35.c4534 b132 b168 b50 b240
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d9047 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 265 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u5x0 (d9041 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u5x0 (d9027 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b42 : v 42 := u7x0 (d9044 v h) b240 b265 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b199 : ¬ v 199 := u9x1 (d8417 v h) b43 b322 b350 b378 b376 b348 b320 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b132 : v 132 := u9x0 (d9046 v h) b168 b43 b240 b51 b50 (neg2 b235) (neg2 b5) (neg2 b2)
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b323 : ¬ v 323 := u3x0 h.g50.c6947 (neg2 b132) b52
  exact u9x9 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353 b51

theorem d9048 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 351 ∨ ¬ v 240 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u5x0 (d9041 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b17 : v 17 := u9x2 (d9019 v h) b379 b351 b381 b297 b353 b51 b50 b295
  have b163 : ¬ v 163 := u11x2 (d9045 v h) b379 b351 b381 b297 b353 b51 b50 b295 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b127 : v 127 := u5x1 h.g39.c5023 b20 b163 b52 (neg2 b240)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  exact u9x9 (d8987 v h) (neg2 b127) (neg2 b240) b90 b51 b52 b50 b295 (neg2 b5) (neg2 b1)

theorem d9049 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 240 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u5x0 (d9041 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b148 : v 148 := u2x1 h.g55.c7407 (neg2 b379)
  have b127 : ¬ v 127 := u3x1 h.g55.c7410 (neg2 b379) b51
  have b122 : ¬ v 122 := u3x1 h.g55.c7409 (neg2 b379) b50
  have b132 : ¬ v 132 := u3x1 h.g55.c7411 (neg2 b379) b52
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b44 : v 44 := u5x2 h.g39.c5041 b20 b127 b52 (neg2 b240)
  have b163 : v 163 := u5x2 h.g39.c5023 b20 b127 b52 (neg2 b240)
  have b6 : v 6 := u5x0 h.g36.c4707 b122 (neg2 b163) b51 (neg2 b235)
  have b27 : v 27 := u5x0 h.g37.c4788 b132 (neg2 b163) b51 (neg2 b235)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b230 : v 230 := u5x4 h.g44.c6178 b16 b122 b48 b56
  exact u5x5 h.g36.c4553 b26 b132 b42 b50 (neg2 b230)

theorem d9050 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u5x0 (d9041 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u6x0 (d9049 v h) (neg2 b240) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b351 : v 351 := u7x1 (d9048 v h) b379 (neg2 b240) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b144 : v 144 := u2x1 h.g53.c7175 (neg2 b351)
  have b127 : ¬ v 127 := u3x1 h.g53.c7178 (neg2 b351) b51
  have b122 : ¬ v 122 := u3x1 h.g53.c7177 (neg2 b351) b50
  have b132 : ¬ v 132 := u3x1 h.g53.c7179 (neg2 b351) b52
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b44 : v 44 := u5x2 h.g39.c5041 b20 b127 b52 (neg2 b240)
  have b163 : v 163 := u5x2 h.g39.c5023 b20 b127 b52 (neg2 b240)
  have b6 : v 6 := u5x0 h.g36.c4707 b122 (neg2 b163) b51 (neg2 b235)
  have b27 : v 27 := u5x0 h.g37.c4788 b132 (neg2 b163) b51 (neg2 b235)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b230 : v 230 := u5x4 h.g43.c5853 b14 b122 b47 b55
  exact u5x5 h.g36.c4553 b26 b132 b42 b50 (neg2 b230)

theorem d9051 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 1 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u5x0 (d8928 v h) (neg2 b7) (neg2 b1) (neg2 b5) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b235 : v 235 := u5x0 (d8991 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u5x0 (d9002 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u5x0 (d9037 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b240 : ¬ v 240 := u5x0 (d9050 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u6x1 (d9047 v h) b240 (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9052 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 27 ∨ ¬ v 41 ∨ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

theorem d9054 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 27 ∨ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  exact u5x5 h.g43.c6015 b31 b132 b47 b55 b240

theorem d9055 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b15 : ¬ v 15 := u8x0 (d9052 v h) (neg2 b27) (neg2 b41) b240 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u7x0 (d9054 v h) (neg2 b27) b240 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b11 : v 11 := u4x0 (d7924 v h) b13 b7 b15
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d9056 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b27 : ¬ v 27 := u6x0 (d9055 v h) b240 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  exact u3x3 h.g45.c6506 (neg2 b270) (neg2 b158) b26

theorem d9061 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 36 ∨ v 189 ∨ v 153 ∨ ¬ v 52 ∨ v 225 ∨ ¬ v 50 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g1.c153 (neg2 b2) (neg2 b50) (neg2 b56)
  have b40 : ¬ v 40 := u4x1 h.g7.c666 (neg2 b36) (neg2 b52) (neg2 b56)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d9062 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 153 ∨ v 17 ∨ v 18 ∨ ¬ v 52 ∨ ¬ v 163 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b56 : ¬ v 56 := u8x0 (d9061 v h) (neg2 b36) b189 b153 (neg2 b52) b225 (neg2 b50) (neg2 b2)
  have b55 : v 55 := u5x3 h.g19.c2582 b51 b73 b74 b56
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c665 (neg2 b36) (neg2 b52) (neg2 b55)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d9063 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 26 ∨ ¬ v 41 ∨ v 18 ∨ ¬ v 163 ∨ v 235 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b199 : v 199 := u5x3 h.g35.c4492 b18 (neg2 b122) b42 b235
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b44 : v 44 := u8x5 (d8994 v h) (neg2 b199) b376 b320 b348 (neg2 b240) b43 b292
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  exact u5x5 h.g14.c1599 b26 b69 b70 b71 b72

theorem d9065 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ v 44 ∨ v 77 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u5x3 h.g10.c954 b7 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d9066 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 44 ∨ v 293 ∨ v 377 ∨ v 349 ∨ v 321 ∨ v 42 ∨ ¬ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  exact u10x10 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b44 b292

theorem d9067 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b18 : ¬ v 18 := u4x0 h.g5.c457 (neg2 b20) (neg2 b50) (neg2 b52)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b261 : ¬ v 261 := u10x0 (d9063 v h) b26 (neg2 b41) b18 (neg2 b163) b235 (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u10x2 (d9062 v h) (neg2 b267) b153 b18 (neg2 b52) (neg2 b163) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b80 : v 80 := u7x0 (d9065 v h) b78 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b371 : v 371 := u5x3 h.g55.c7356 (neg2 b80) b369 b370 b372
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  have b204 : ¬ v 204 := u3x1 h.g54.c7344 (neg2 b371) b28
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b230 : ¬ v 230 := u5x4 h.g36.c4547 b26 b132 b42 b204
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b16 : ¬ v 16 := u4x1 h.g2.c218 (neg2 b8) (neg2 b20) (neg2 b24)
  exact u5x5 h.g44.c6175 b16 b122 b48 (neg2 b220) b230

theorem d9068 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 58 ∨ v 270 ∨ v 27 ∨ v 42 ∨ v 18 ∨ v 265 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b199 : v 199 := u5x3 (d8903 v h) b18 b58 (neg2 b266) b42
  exact u3x3 h.g45.c6515 (neg2 b271) (neg2 b199) b27

theorem d9069 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 60 ∨ v 94 ∨ v 383 ∨ v 355 ∨ v 382 ∨ v 354 ∨ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9070 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b18 : ¬ v 18 := u4x0 h.g5.c457 (neg2 b20) (neg2 b50) (neg2 b52)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : ¬ v 27 := u10x0 (d9067 v h) (neg2 b41) (neg2 b20) (neg2 b163) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b267 : v 267 := u8x0 (d9068 v h) b58 b270 b27 b42 b18 b265 b269
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u10x2 (d9062 v h) (neg2 b267) b153 b18 (neg2 b52) (neg2 b163) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b204 : ¬ v 204 := u8x0 (d9069 v h) b60 b94 b383 b355 b382 b354 b93
  have b26 : v 26 := u5x0 h.g36.c4548 b132 b42 b204 b58
  have b28 : ¬ v 28 := u4x1 h.g6.c569 (neg2 b26) (neg2 b50) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u7x7 (d9065 v h) b80 b78 b44 b77 (neg2 b41) b7 (neg2 b1)

theorem d9071 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 42 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 240 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b57 : v 57 := u4x1 (d7992 v h) b3 b41 b49
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b322 : ¬ v 322 := u3x0 h.g50.c6936 (neg2 b230) b42
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b43 : v 43 := u9x0 (d8417 v h) (neg2 b199) b322 b350 b378 b376 b348 b320 b85
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b204 : v 204 := u5x3 h.g36.c4548 b26 b132 b42 b58
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  exact u4x4 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43) (neg2 b44)

theorem d9072 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 41 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 235 ∨ ¬ v 240 ∨ v 265 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b267 : ¬ v 267 := u9x0 (d9071 v h) b42 b41 (neg2 b163) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b199 : v 199 := u5x3 h.g35.c4492 b18 (neg2 b122) b42 b235
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  exact u5x5 h.g12.c1355 b18 b69 b70 b71 b72

theorem d9073 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 27 ∨ v 204 ∨ ¬ v 42 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g42.c5740 b30 b38 b46 b204 b62

theorem d9074 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 163 ∨ v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b18 : ¬ v 18 := u4x0 h.g5.c457 (neg2 b20) (neg2 b50) (neg2 b52)
  have b41 : ¬ v 41 := u9x0 (d9070 v h) (neg2 b20) (neg2 b163) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b42 : v 42 := u12x0 (d9072 v h) b41 b18 (neg2 b20) (neg2 b163) b235 (neg2 b240) b265 b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g8.c709 (neg2 b42) (neg2 b50) (neg2 b52)
  have b199 : ¬ v 199 := u8x0 (d8994 v h) b376 b320 b348 (neg2 b240) b44 b43 b292
  have b204 : ¬ v 204 := u5x0 (d8963 v h) (neg2 b240) b41 b44 b292
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : ¬ v 26 := u7x0 (d8945 v h) b272 (neg2 b163) b271 (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b57 : v 57 := u5x4 h.g34.c4304 b25 b132 b41 b204
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b35 : v 35 := u5x1 h.g37.c4762 b6 (neg2 b163) b51 b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b11 : ¬ v 11 := u9x0 (d9073 v h) (neg2 b35) (neg2 b57) (neg2 b27) b204 (neg2 b42) (neg2 b5) (neg2 b2) (neg2 b1)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b36 : v 36 := u5x1 h.g39.c4999 b8 (neg2 b168) b194 (neg2 b240)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b95 : ¬ v 95 := u3x1 h.g22.c3183 (neg2 b111) b60
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  exact u3x3 h.g23.c3257 (neg2 b121) (neg2 b96) b58

theorem d9075 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 204 ∨ ¬ v 199 ∨ ¬ v 41 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b26 : v 26 := u5x0 h.g36.c4548 b132 b42 b204 b58
  have b28 : ¬ v 28 := u4x1 h.g6.c569 (neg2 b26) (neg2 b50) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 (d7898 v h) b80 b78 b79 b7

theorem d9076 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 41 ∨ v 20 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b27 : v 27 := u10x0 (d9075 v h) b204 (neg2 b199) (neg2 b41) (neg2 b163) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9077 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 266 ∨ v 272 ∨ ¬ v 41 ∨ ¬ v 163 ∨ v 235 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b26 : v 26 := u10x1 (d9063 v h) (neg2 b261) (neg2 b41) b18 (neg2 b163) b235 (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x3 h.g35.c4492 b18 (neg2 b122) b42 b235
  exact u7x7 (d8984 v h) (neg2 b26) b272 (neg2 b199) (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)

theorem d9078 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 163 ∨ v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u8x0 (d9074 v h) (neg2 b163) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u9x0 (d9076 v h) (neg2 b41) b20 (neg2 b163) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d9077 v h) (neg2 b266) b272 (neg2 b41) (neg2 b163) b235 (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u15x15 (d8971 v h) (neg2 b240) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281

theorem d9079 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 41 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b42 : v 42 := u9x1 (d9071 v h) (neg2 b267) b41 (neg2 b163) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g8.c709 (neg2 b42) (neg2 b50) (neg2 b52)
  exact u8x8 (d8994 v h) (neg2 b199) b376 b320 b348 (neg2 b240) b44 b43 b292

theorem d9080 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b20 : ¬ v 20 := u8x0 (d9074 v h) (neg2 b163) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u8x0 (d9078 v h) (neg2 b163) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b267 : ¬ v 267 := u8x0 (d9079 v h) b41 (neg2 b163) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  exact u15x15 (d8971 v h) (neg2 b240) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281

theorem d9081 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 26 ∨ ¬ v 102 ∨ ¬ v 8 ∨ v 122 ∨ ¬ v 41 ∨ ¬ v 267 ∨ v 51 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b204 : v 204 := u5x3 h.g36.c4548 b26 b132 b42 b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b60 : v 60 := u8x1 (d9069 v h) (neg2 b204) b94 b383 b355 b382 b354 b93
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d9082 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 77 ∨ v 78 ∨ v 44 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b15 : v 15 := u5x4 h.g10.c950 b7 b77 b78 b79
  exact u4x4 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41) (neg2 b48)

theorem d9083 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 52 ∨ v 186 ∨ v 114 ∨ ¬ v 102 ∨ v 153 ∨ ¬ v 8 ∨ v 44 ∨ ¬ v 41 ∨ ¬ v 267 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b27 : v 27 := u11x0 (d9081 v h) b26 (neg2 b102) (neg2 b8) b122 (neg2 b41) (neg2 b267) b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u7x0 (d9065 v h) b78 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b79 : v 79 := u7x0 (d9082 v h) b77 b78 b44 (neg2 b41) b7 (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b34 : v 34 := u3x2 h.g25.c3463 (neg2 b154) (neg2 b81)
  exact u4x4 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50) (neg2 b52)

theorem d9084 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 186 ∨ v 114 ∨ ¬ v 102 ∨ v 153 ∨ ¬ v 8 ∨ v 44 ∨ ¬ v 41 ∨ ¬ v 267 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u15x0 (d9083 v h) (neg2 b52) b186 b114 (neg2 b102) b153 (neg2 b8) b44 (neg2 b41) (neg2 b267) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x1 h.g6.c569 (neg2 b26) (neg2 b50) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9085 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 113 ∨ v 114 ∨ ¬ v 102 ∨ ¬ v 8 ∨ v 122 ∨ v 44 ∨ ¬ v 41 ∨ ¬ v 267 ∨ v 51 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b27 : v 27 := u11x0 (d9081 v h) b26 (neg2 b102) (neg2 b8) b122 (neg2 b41) (neg2 b267) b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u7x0 (d9065 v h) b78 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b79 : v 79 := u7x0 (d9082 v h) b77 b78 b44 (neg2 b41) b7 (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d9086 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 267 ∨ ¬ v 17 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b52 : ¬ v 52 := u14x0 (d9084 v h) b186 b114 (neg2 b102) b153 (neg2 b8) b44 (neg2 b41) (neg2 b267) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4933 b7 b44 b52 (neg2 b240)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b26 : v 26 := u13x0 (d9085 v h) b113 b114 (neg2 b102) (neg2 b8) b122 b44 (neg2 b41) (neg2 b267) b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  exact u4x4 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57) (neg2 b59)

theorem d9087 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 168 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 356 ∨ v 328 ∨ v 384 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9088 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 204 ∨ v 43 ∨ ¬ v 199 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b27 : v 27 := u5x0 h.g37.c4792 b132 b43 b204 b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b52 : ¬ v 52 := u4x1 h.g9.c765 (neg2 b50) (neg2 b58) (neg2 b60)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9089 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 168 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 371 ∨ v 343 ∨ v 315 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 (d7898 v h) b80 b78 b79 b7

theorem d9090 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 267 ∨ ¬ v 17 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b20 : ¬ v 20 := u9x0 (d9086 v h) (neg2 b41) (neg2 b267) (neg2 b17) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b58 : ¬ v 58 := u9x0 (d9088 v h) b204 b43 (neg2 b199) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4548 b132 b42 b204 b58
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b28 : v 28 := u10x0 (d9089 v h) (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  have b52 : ¬ v 52 := u4x3 h.g6.c569 (neg2 b26) (neg2 b28) (neg2 b50)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9091 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 316 ∨ v 288 ∨ v 372 ∨ v 344 ∨ v 287 ∨ v 371 ∨ v 343 ∨ v 315 ∨ v 370 ∨ v 314 ∨ v 286 ∨ v 342 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : ¬ v 287 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b313 : ¬ v 313 := u3x0 h.g49.c6862 (neg2 b122) b26
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9092 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 26 ∨ ¬ v 20 ∨ v 41 ∨ ¬ v 262 ∨ ¬ v 199 ∨ ¬ v 17 ∨ ¬ v 240 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b59 : v 59 := u5x4 h.g37.c4777 b27 b132 b168 (neg2 b199)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b204 : v 204 := u5x3 h.g36.c4539 b26 b132 (neg2 b158) b58
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b122 : ¬ v 122 := u14x0 (d9091 v h) b316 b288 b372 b344 b287 b371 b343 b315 b370 b314 b286 b342 b26
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b60 : ¬ v 60 := u4x3 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b59)
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b94 : v 94 := u8x2 (d9069 v h) (neg2 b204) b60 b383 b355 b382 b354 b93
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d9093 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 43 ∨ v 42 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b350 : ¬ v 350 := u3x0 h.g52.c7168 (neg2 b230) b42
  have b378 : ¬ v 378 := u3x0 h.g55.c7400 (neg2 b230) b42
  have b322 : ¬ v 322 := u3x0 h.g50.c6936 (neg2 b230) b42
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d9095 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 204 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 370 ∨ v 314 ∨ v 342 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 (d7898 v h) b80 b78 b79 b7

theorem d9096 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 28 ∨ ¬ v 204 ∨ v 58 ∨ ¬ v 27 ∨ ¬ v 158 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b27) (neg2 b28)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  exact u5x5 h.g20.c2818 b58 b69 b70 b71 b72

theorem d9097 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 20 ∨ v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b163 : ¬ v 163 := u7x0 (d9080 v h) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u4x2 (d7999 v h) b49 b235 b163
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b41 : ¬ v 41 := u8x0 (d9090 v h) (neg2 b267) (neg2 b17) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b27 : v 27 := u12x0 (d9092 v h) b26 (neg2 b20) b41 (neg2 b262) (neg2 b199) (neg2 b17) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b204 : v 204 := u5x3 h.g36.c4539 b26 b132 (neg2 b158) b58
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b43 : ¬ v 43 := u4x2 h.g6.c546 (neg2 b27) (neg2 b28) (neg2 b44)
  have b6 : ¬ v 6 := u10x0 (d9096 v h) (neg2 b28) (neg2 b204) b58 (neg2 b27) (neg2 b158) (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : v 122 := u5x1 h.g37.c4717 b6 b43 b51 b59
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9098 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 41 ∨ ¬ v 199 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b168 : v 168 := u5x2 h.g37.c4777 b27 b132 (neg2 b199) b59
  have b28 : v 28 := u10x0 (d9089 v h) (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  have b52 : ¬ v 52 := u4x3 h.g6.c569 (neg2 b26) (neg2 b28) (neg2 b50)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9099 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b163 : ¬ v 163 := u7x0 (d9080 v h) b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u4x2 (d7999 v h) b49 b235 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : ¬ v 41 := u8x0 (d9090 v h) (neg2 b267) (neg2 b17) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u8x0 (d9098 v h) b41 (neg2 b199) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u8x1 (d9097 v h) b26 b235 b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b25 : v 25 := u5x0 h.g34.c4304 b132 b41 b204 b57
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b168 : v 168 := u5x2 h.g37.c4777 b27 b132 (neg2 b199) b59
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b52 : ¬ v 52 := u4x1 h.g9.c765 (neg2 b50) (neg2 b58) (neg2 b60)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9100 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b235 : v 235 := u6x0 (d9099 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b17 : ¬ v 17 := u8x2 (d9090 v h) (neg2 b41) (neg2 b267) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b27 : v 27 := u5x0 h.g37.c4797 b132 b43 b51 (neg2 b235)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b204 : v 204 := u5x3 h.g36.c4539 b26 b132 (neg2 b158) b58
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b6 : ¬ v 6 := u10x0 (d9096 v h) (neg2 b28) (neg2 b204) b58 (neg2 b27) (neg2 b158) (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : v 122 := u5x1 h.g37.c4716 b6 b43 b51 (neg2 b235)
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b85 : v 85 := u9x8 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320
  exact u4x4 h.g47.c6710 (neg2 b85) b292 b293 b294

theorem d9101 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 199 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d9102 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 43 ∨ v 26 ∨ v 41 ∨ ¬ v 158 ∨ ¬ v 240 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : v 204 := u5x3 h.g36.c4539 b26 b132 (neg2 b158) b58
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  exact u4x4 h.g6.c546 (neg2 b27) (neg2 b28) (neg2 b43) (neg2 b44)

theorem d9103 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b240 : v 240 := u6x0 (d9056 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u6x0 (d9099 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : ¬ v 41 := u6x0 (d9100 v h) b265 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b26 : ¬ v 26 := u8x0 (d9098 v h) b41 (neg2 b199) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b27 : ¬ v 27 := u10x0 (d9102 v h) (neg2 b43) b26 b41 (neg2 b158) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9104 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 240 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 127 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b20 : v 20 := u13x11 (d8990 v h) (neg2 b199) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b19 b51 b281
  have b44 : v 44 := u6x4 (d8949 v h) (neg2 b240) (neg2 b199) (neg2 b127) b43 b292
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d9105 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 204 ∨ v 320 ∨ v 348 ∨ v 376 ∨ v 292 ∨ ¬ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  exact u10x10 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b44 b292

theorem d9106 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 320 ∨ v 348 ∨ v 376 ∨ v 292 ∨ ¬ v 41 ∨ ¬ v 240 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ ¬ v 17 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b44 : v 44 := u7x0 (d9105 v h) (neg2 b204) b320 b348 b376 b292 (neg2 b240)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u13x13 (d8944 v h) (neg2 b240) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73

theorem d9107 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b199 : ¬ v 199 := u12x0 (d9104 v h) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) (neg2 b127) b51
  have b204 : ¬ v 204 := u17x0 (d9106 v h) b320 b348 b376 b292 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b281 (neg2 b17) b51
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b163 : ¬ v 163 := u7x2 (d8945 v h) (neg2 b26) b272 b271 (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x4 h.g37.c4791 b27 b132 b43 b204
  have b59 : v 59 := u5x4 h.g38.c4825 b27 (neg2 b127) b43 b51
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9108 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u6x0 (d9107 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b26 : ¬ v 26 := u8x0 (d9098 v h) b41 (neg2 b199) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : v 27 := u12x0 (d9092 v h) b26 (neg2 b20) b41 (neg2 b262) (neg2 b199) (neg2 b17) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b43 : ¬ v 43 := u10x1 (d9102 v h) (neg2 b27) b26 b41 (neg2 b158) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b6 : ¬ v 6 := u10x0 (d9096 v h) (neg2 b28) (neg2 b204) b58 (neg2 b27) (neg2 b158) (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u5x5 h.g37.c4741 b6 (neg2 b127) b43 (neg2 b199) b59

theorem d9109 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 204 ∨ v 370 ∨ v 314 ∨ v 342 ∨ v 43 ∨ ¬ v 20 ∨ v 41 ∨ ¬ v 240 ∨ ¬ v 17 ∨ ¬ v 127 ∨ v 49 ∨ v 51 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b59 : v 59 := u5x4 h.g38.c4825 b27 (neg2 b127) b43 b51
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25) (neg2 b28)

theorem d9110 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 43 ∨ ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u6x0 (d9107 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b27 : v 27 := u16x0 (d9109 v h) (neg2 b204) b370 b314 b342 b43 (neg2 b20) b41 (neg2 b240) (neg2 b17) (neg2 b127) b49 b51 b7 (neg2 b5) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b6 : ¬ v 6 := u10x0 (d9096 v h) (neg2 b28) (neg2 b204) b58 (neg2 b27) (neg2 b158) (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  exact u5x5 h.g37.c4744 b6 (neg2 b127) b43 b51 b59

theorem d9111 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u6x0 (d9107 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u8x0 (d9110 v h) b43 (neg2 b20) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b59 : v 59 := u5x4 h.g38.c4825 b27 (neg2 b127) b43 b51
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  exact u4x4 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57) (neg2 b59)

theorem d9112 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u7x0 (d9111 v h) (neg2 b20) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u6x0 (d9107 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b27 : ¬ v 27 := u10x0 (d9102 v h) (neg2 b43) b26 b41 (neg2 b158) (neg2 b240) b49 (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b25 : ¬ v 25 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b28)
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b168 : v 168 := u5x2 h.g37.c4807 b27 (neg2 b127) b51 b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9113 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 94 ∨ v 299 ∨ v 383 ∨ v 355 ∨ v 354 ∨ v 382 ∨ v 298 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  have b93 : v 93 := u8x7 (d9069 v h) (neg2 b204) b60 b94 b383 b355 b382 b354
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d9115 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 168 ∨ ¬ v 240 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9116 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u6x0 (d9107 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : ¬ v 199 := u7x0 (d9108 v h) (neg2 b20) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : v 43 := u7x0 (d9111 v h) (neg2 b20) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b26 : v 26 := u7x0 (d9112 v h) (neg2 b20) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b225 : ¬ v 225 := u5x4 h.g34.c4309 b25 b132 b41 b49
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b168 : v 168 := u5x2 h.g37.c4807 b27 (neg2 b127) b51 b59
  have b34 : v 34 := u5x1 h.g35.c4521 b18 b42 b199 b58
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b4 : ¬ v 4 := u4x0 h.g3.c317 (neg2 b8) (neg2 b50) (neg2 b52)
  have b36 : ¬ v 36 := u4x1 h.g7.c653 (neg2 b34) (neg2 b50) (neg2 b52)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  exact u3x3 h.g48.c6811 (neg2 b307) (neg2 b189) b3

theorem d9117 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 20 ∨ ¬ v 240 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  exact u15x15 (d8971 v h) (neg2 b240) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281

theorem d9118 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b41 : ¬ v 41 := u6x0 (d9107 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d9116 v h) (neg2 b240) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u13x0 (d8990 v h) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b19 b51 b20 b281
  have b204 : ¬ v 204 := u12x0 (d9117 v h) b20 (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b281 b51
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b36 : v 36 := u5x1 h.g39.c5080 b20 (neg2 b168) b199 (neg2 b240)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b34 : ¬ v 34 := u4x0 h.g7.c653 (neg2 b36) (neg2 b50) (neg2 b52)
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b163 : ¬ v 163 := u7x2 (d8945 v h) (neg2 b26) b272 b271 (neg2 b5) (neg2 b2) (neg2 b1)
  exact u5x5 h.g35.c4503 b18 b34 b163 b199 b58

theorem d9119 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 370 ∨ v 314 ∨ v 286 ∨ v 342 ∨ ¬ v 204 ∨ v 26 ∨ ¬ v 25 ∨ v 41 ∨ ¬ v 8 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 285 ∨ ¬ v 17 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6654 (neg2 b230) b26
  have b316 : ¬ v 316 := u3x0 h.g49.c6886 (neg2 b230) b26
  have b344 : ¬ v 344 := u3x0 h.g52.c7118 (neg2 b230) b26
  have b372 : ¬ v 372 := u3x0 h.g54.c7350 (neg2 b230) b26
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9120 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 33 ∨ v 189 ∨ ¬ v 204 ∨ ¬ v 168 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d9121 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 155 ∨ ¬ v 256 ∨ v 58 ∨ v 28 ∨ v 253 ∨ v 249 ∨ v 26 ∨ v 154 ∨ v 341 ∨ ¬ v 158 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b95 : v 95 := u2x1 h.g33.c4112 (neg2 b255)
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b79 : ¬ v 79 := u9x3 (d7665 v h) b94 b96 b28 b26 b341 b249 (neg2 b158) b7
  exact u4x4 (d7898 v h) b80 b78 b79 b7

theorem d9122 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 256 ∨ v 58 ∨ v 28 ∨ v 6 ∨ v 4 ∨ v 253 ∨ v 249 ∨ v 26 ∨ v 154 ∨ v 341 ∨ ¬ v 158 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b102 : ¬ v 102 := u12x0 (d9121 v h) b155 (neg2 b256) b58 b28 b253 b249 b26 b154 b341 (neg2 b158) b7
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u3x3 h.g22.c3129 (neg2 b105) (neg2 b69) b6

theorem d9123 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 124 ∨ v 78 ∨ v 77 ∨ v 52 ∨ v 123 ∨ v 27 ∨ ¬ v 127 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3289 (neg2 b92) b51
  have b79 : v 79 := u5x3 h.g20.c2656 b52 b77 b78 (neg2 b92)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  exact u3x3 h.g24.c3279 (neg2 b125) (neg2 b79) b27

theorem d9124 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 52 ∨ v 123 ∨ v 6 ∨ v 20 ∨ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 127 ∨ v 89 ∨ v 51 ∨ v 109 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b92 : ¬ v 92 := u9x0 (d9123 v h) b124 b78 b77 b52 b123 b27 (neg2 b127) b51
  have b91 : ¬ v 91 := u3x1 h.g22.c3182 (neg2 b111) b52
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9125 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 28 ∨ v 6 ∨ v 4 ∨ v 57 ∨ v 20 ∨ v 199 ∨ ¬ v 204 ∨ v 26 ∨ v 154 ∨ v 42 ∨ ¬ v 168 ∨ v 27 ∨ ¬ v 158 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 127 ∨ v 51 ∨ ¬ v 50 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b34 : v 34 := u5x1 h.g35.c4521 b18 b42 b199 b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b36 : v 36 := u6x0 (d9120 v h) b33 b189 (neg2 b204) (neg2 b168) b7
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b102 : v 102 := u12x0 (d9124 v h) b52 b123 b6 b20 b26 b27 b19 (neg2 b127) b89 b51 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b256 : ¬ v 256 := u13x1 (d9122 v h) (neg2 b70) b58 b28 b6 b4 b253 b249 b26 b154 b341 (neg2 b158) b7
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b372 : ¬ v 372 := u2x0 h.g54.c7348 b256
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : v 79 := u4x2 (d7898 v h) b80 b78 b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  exact u5x5 h.g13.c1469 b20 (neg2 b73) b78 b23 b80

theorem d9126 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 57 ∨ ¬ v 204 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9127 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 60 ∨ ¬ v 58 ∨ v 199 ∨ ¬ v 204 ∨ ¬ v 168 ∨ ¬ v 158 ∨ v 18 ∨ v 49 ∨ v 51 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b34 : ¬ v 34 := u4x0 h.g8.c681 (neg2 b36) (neg2 b58) (neg2 b60)
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9128 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b240 : ¬ v 240 := u5x0 (d9118 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u6x0 (d9055 v h) b240 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b204 : v 204 := u5x3 h.g36.c4546 b26 b132 b42 b240
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b20 : ¬ v 20 := u16x0 (d9119 v h) b370 b314 b286 b342 (neg2 b204) b26 (neg2 b25) b41 (neg2 b8) b369 b341 b313 b285 (neg2 b17) b49
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b58 : v 58 := u22x0 (d9125 v h) b28 b6 b4 b57 b20 b199 (neg2 b204) b26 b154 b42 (neg2 b168) b27 (neg2 b158) b19 (neg2 b17) (neg2 b127) b51 (neg2 b50) b7 (neg2 b2) (neg2 b1)
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b52 : v 52 := u11x0 (d9127 v h) (neg2 b60) (neg2 b58) b199 (neg2 b204) (neg2 b168) (neg2 b158) b18 b49 b51 b7
  exact u4x4 h.g9.c765 (neg2 b50) (neg2 b52) (neg2 b58) (neg2 b60)

theorem d9129 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 52 ∨ v 123 ∨ v 58 ∨ ¬ v 57 ∨ v 20 ∨ ¬ v 204 ∨ v 26 ∨ ¬ v 8 ∨ v 27 ∨ v 19 ∨ ¬ v 127 ∨ v 89 ∨ v 51 ∨ v 109 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b102 : v 102 := u12x0 (d9124 v h) b52 b123 b6 b20 b26 b27 b19 (neg2 b127) b89 b51 b109
  have b94 : v 94 := u9x1 (d9113 v h) (neg2 b204) b299 b383 b355 b354 b382 b298 b60
  exact u3x3 h.g22.c3109 (neg2 b102) (neg2 b94) b58

theorem d9130 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 283 ∨ v 367 ∨ v 311 ∨ v 339 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ v 18 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b312 : ¬ v 312 := u3x0 h.g49.c6853 (neg2 b230) b18
  have b284 : ¬ v 284 := u3x0 h.g47.c6621 (neg2 b230) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g19.c2574 b51 b73 b74 b75 b76

theorem d9131 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b265 : v 265 := u5x0 (d9103 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b240 : ¬ v 240 := u5x0 (d9118 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u6x0 (d9055 v h) b240 (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b204 : v 204 := u5x3 h.g36.c4546 b26 b132 b42 b240
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b20 : ¬ v 20 := u16x0 (d9119 v h) b370 b314 b286 b342 (neg2 b204) b26 (neg2 b25) b41 (neg2 b8) b369 b341 b313 b285 (neg2 b17) b49
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b57 : v 57 := u5x0 (d9128 v h) (neg2 b50) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b34 : v 34 := u5x1 h.g35.c4521 b18 b42 b199 b58
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b230 : ¬ v 230 := u15x0 (d9130 v h) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b52 : v 52 := u17x1 (d9129 v h) (neg2 b3) b123 b58 (neg2 b57) b20 (neg2 b204) b26 (neg2 b8) b27 b19 (neg2 b127) b89 b51 b109 (neg2 b5) (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c5072 b20 b163 b199 b60
  exact u4x4 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50) (neg2 b52)

theorem d9132 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 52 ∨ v 89 ∨ v 379 ∨ v 323 ∨ v 351 ∨ ¬ v 168 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b353 : ¬ v 353 := u3x0 h.g53.c7193 (neg2 b230) b50
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9133 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 35 ∨ ¬ v 276 ∨ ¬ v 51 ∨ ¬ v 3 ∨ ¬ v 42 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g42.c5583 b12 b38 b46 b54 (neg2 b248)

theorem d9134 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 315 ∨ ¬ v 17 ∨ v 194 ∨ v 314 ∨ ¬ v 204 ∨ ¬ v 51 ∨ v 158 ∨ ¬ v 42 ∨ ¬ v 168 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b313 : ¬ v 313 := u3x0 h.g49.c6862 (neg2 b122) b26
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b230 : ¬ v 230 := u8x0 (d9132 v h) b52 b89 b379 b323 b351 (neg2 b168) b50
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b248 : ¬ v 248 := u9x0 (d9133 v h) (neg2 b35) (neg2 b276) (neg2 b51) (neg2 b3) (neg2 b42) (neg2 b5) (neg2 b2) (neg2 b1)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b91 : ¬ v 91 := u3x1 h.g22.c3182 (neg2 b111) b52
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  exact u3x3 h.g23.c3256 (neg2 b121) (neg2 b92) b50

theorem d9135 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 52 ∨ v 194 ∨ ¬ v 204 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 6 ∨ v 43 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b59 : ¬ v 59 := u4x2 h.g9.c770 (neg2 b51) (neg2 b52) (neg2 b60)
  have b35 : v 35 := u5x1 h.g37.c4765 b6 b43 b194 b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  exact u6x6 (d9120 v h) b36 b33 b189 (neg2 b204) (neg2 b168) b7

theorem d9136 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 194 ∨ ¬ v 25 ∨ v 314 ∨ ¬ v 204 ∨ ¬ v 51 ∨ v 158 ∨ ¬ v 42 ∨ ¬ v 168 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b52 : v 52 := u14x0 (d9134 v h) b315 (neg2 b17) b194 b314 (neg2 b204) (neg2 b51) b158 (neg2 b42) (neg2 b168) b26 (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u12x0 (d9135 v h) (neg2 b52) b194 (neg2 b204) (neg2 b51) (neg2 b163) b6 b43 (neg2 b168) b7 (neg2 b5) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b35 : v 35 := u5x1 h.g37.c4765 b6 b43 b194 b59
  have b36 : v 36 := u5x1 h.g39.c4991 b8 b158 b194 b60
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9137 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 344 ∨ v 316 ∨ v 288 ∨ v 372 ∨ v 286 ∨ v 342 ∨ v 314 ∨ v 370 ∨ ¬ v 204 ∨ ¬ v 122 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  exact u14x14 (d9091 v h) (neg2 b122) b316 b288 b372 b344 b287 b371 b343 b315 b370 b314 b286 b342 b26

theorem d9138 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 26 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u5x2 h.g36.c4543 b26 b132 b50 b240
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g36.c4552 b26 b132 b50 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b168 : v 168 := u5x2 h.g35.c4534 b26 b132 b50 b240
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b204 : v 204 := u5x3 h.g37.c4781 b27 b132 (neg2 b163) b240
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b17 : ¬ v 17 := u13x0 (d9136 v h) b194 (neg2 b25) b314 (neg2 b204) (neg2 b51) b158 (neg2 b42) (neg2 b168) b26 (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b28 : v 28 := u12x0 (d9137 v h) b344 b316 b288 b372 b286 b342 b314 b370 (neg2 b204) (neg2 b122) b26
  have b60 : ¬ v 60 := u4x3 h.g7.c591 (neg2 b25) (neg2 b28) (neg2 b57)
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b94 : v 94 := u9x1 (d9113 v h) (neg2 b204) b299 b383 b355 b354 b382 b298 b60
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d9139 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 26 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g36.c4552 b26 b132 b50 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b27 : v 27 := u6x0 (d9138 v h) b26 b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d9140 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 316 ∨ v 308 ∨ ¬ v 204 ∨ ¬ v 49 ∨ ¬ v 27 ∨ v 158 ∨ ¬ v 168 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b313 : ¬ v 313 := u3x0 h.g49.c6862 (neg2 b122) b26
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b35 : v 35 := u5x1 h.g37.c4751 b6 b158 b51 b230
  have b36 : v 36 := u5x1 h.g39.c4995 b8 b158 b52 b230
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b91 : ¬ v 91 := u3x1 h.g22.c3182 (neg2 b111) b52
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  exact u3x3 h.g23.c3256 (neg2 b121) (neg2 b92) b50

theorem d9141 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 310 ∨ v 19 ∨ v 105 ∨ v 309 ∨ v 312 ∨ v 308 ∨ v 306 ∨ v 305 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d7533 v h) (neg2 b107) b102

theorem d9142 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : v 168 := u5x2 h.g35.c4534 b26 b132 b50 b240
  have b42 : v 42 := u5x2 h.g36.c4552 b26 b132 b50 b240
  have b158 : ¬ v 158 := u5x2 h.g36.c4543 b26 b132 b50 b240
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b27 : v 27 := u6x0 (d9138 v h) b26 b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b11 : ¬ v 11 := u6x0 (d9139 v h) b26 b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b17 : ¬ v 17 := u12x0 (d9140 v h) b316 b308 (neg2 b204) (neg2 b49) (neg2 b27) b158 (neg2 b168) b26 (neg2 b5) (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : v 35 := u5x1 h.g37.c4751 b6 b158 b51 b230
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b36 : v 36 := u6x0 (d9120 v h) b33 b189 (neg2 b204) (neg2 b168) b7
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b199 : ¬ v 199 := u10x0 (d9141 v h) b310 b19 b105 b309 b312 b308 b306 b305 b6
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  exact u9x9 (d9019 v h) b379 b351 b17 b381 b297 b353 b51 b50 b295

theorem d9143 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 194 ∨ v 57 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6986 (neg2 b194) b58
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9144 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 293 ∨ v 321 ∨ v 349 ∨ v 377 ∨ ¬ v 127 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d9145 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 127 ∨ ¬ v 36 ∨ ¬ v 204 ∨ ¬ v 51 ∨ v 43 ∨ ¬ v 168 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 158 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b59 : v 59 := u5x4 h.g37.c4738 b6 (neg2 b127) b43 b194
  have b230 : v 230 := u5x4 h.g37.c4736 b6 (neg2 b127) b43 b194
  have b52 : ¬ v 52 := u4x1 h.g9.c770 (neg2 b51) (neg2 b59) (neg2 b60)
  exact u8x8 (d9132 v h) (neg2 b230) b52 b89 b379 b323 b351 (neg2 b168) b50

theorem d9146 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 18 ∨ ¬ v 36 ∨ ¬ v 204 ∨ v 199 ∨ ¬ v 51 ∨ ¬ v 168 ∨ ¬ v 41 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 158 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b235 : ¬ v 235 := u7x0 (d9144 v h) b293 b321 b349 b377 (neg2 b127) b43
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b57 : v 57 := u15x0 (d9145 v h) (neg2 b34) b6 (neg2 b127) (neg2 b36) (neg2 b204) (neg2 b51) b43 (neg2 b168) b379 b351 b323 b89 (neg2 b158) b50
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b94 : v 94 := u9x1 (d9113 v h) (neg2 b204) b299 b383 b355 b354 b382 b298 b60
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d9147 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 57 ∨ v 230 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 36 ∨ ¬ v 204 ∨ ¬ v 51 ∨ v 43 ∨ v 42 ∨ ¬ v 168 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 158 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  have b34 : ¬ v 34 := u15x1 (d9145 v h) b57 b6 (neg2 b127) (neg2 b36) (neg2 b204) (neg2 b51) b43 (neg2 b168) b379 b351 b323 b89 (neg2 b158) b50
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b321 : ¬ v 321 := u3x0 h.g50.c6928 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b293 : ¬ v 293 := u3x0 h.g47.c6696 (neg2 b194) b42
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  exact u7x7 (d9144 v h) (neg2 b235) b293 b321 b349 b377 (neg2 b127) b43

theorem d9148 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 189 ∨ ¬ v 34 ∨ v 225 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d9149 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 30 ∨ v 342 ∨ v 370 ∨ v 343 ∨ v 371 ∨ v 20 ∨ ¬ v 17 ∨ v 25 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7354 (neg2 b248) b30
  have b344 : ¬ v 344 := u3x0 h.g52.c7122 (neg2 b248) b30
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  exact u4x4 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17) (neg2 b22)

theorem d9150 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 11 ∨ v 78 ∨ v 30 ∨ ¬ v 41 ∨ v 77 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u7x0 (d9065 v h) b78 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b79 : v 79 := u7x0 (d9082 v h) b77 b78 b44 (neg2 b41) b7 (neg2 b1)
  exact u4x4 (d7686 v h) b30 (neg2 b79) (neg2 b80) b11

theorem d9151 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 57 ∨ v 20 ∨ ¬ v 17 ∨ v 49 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b199 : ¬ v 199 := u5x3 h.g37.c4793 b27 b132 b43 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b3 : ¬ v 3 := u16x0 (d9146 v h) b18 (neg2 b36) (neg2 b204) b199 (neg2 b51) (neg2 b168) (neg2 b41) b379 b351 b323 b89 (neg2 b158) (neg2 b5) (neg2 b2) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b6 : v 6 := u17x0 (d9147 v h) b57 b230 (neg2 b127) b18 (neg2 b36) (neg2 b204) (neg2 b51) b43 b42 (neg2 b168) b379 b351 b323 b89 (neg2 b158) b50
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b34 : v 34 := u5x1 h.g35.c4527 b18 b42 b50 b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b248 : ¬ v 248 := u11x0 (d9149 v h) b30 b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b46 : v 46 := u5x2 h.g42.c5687 b30 b132 (neg2 b212) b240
  have b11 : ¬ v 11 := u4x1 h.g1.c117 (neg2 b1) (neg2 b41) (neg2 b46)
  have b44 : v 44 := u8x0 (d9150 v h) b11 b78 b30 (neg2 b41) b77 b7 (neg2 b1)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d9152 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 20 ∨ ¬ v 17 ∨ v 49 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b58 : v 58 := u10x0 (d9151 v h) b57 b20 (neg2 b17) b49 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b28 : ¬ v 28 := u4x1 h.g7.c597 (neg2 b26) (neg2 b58) (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g8.c681 (neg2 b36) (neg2 b58) (neg2 b60)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 (d7898 v h) b80 b78 b79 b7

theorem d9153 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 44 ∨ v 306 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 315 ∨ v 343 ∨ v 371 ∨ v 20 ∨ ¬ v 70 ∨ v 305 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 25 ∨ v 240 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b248 : ¬ v 248 := u11x0 (d9149 v h) b30 b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u8x1 (d9150 v h) b44 b78 b30 (neg2 b41) b77 b7 (neg2 b1)
  have b46 : v 46 := u5x2 h.g42.c5687 b30 b132 (neg2 b212) b240
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d9154 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 46 ∨ ¬ v 248 ∨ v 363 ∨ v 335 ∨ v 362 ∨ v 334 ∨ v 3 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d9155 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 17 ∨ v 49 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b199 : ¬ v 199 := u5x3 h.g37.c4793 b27 b132 b43 b240
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b3 : ¬ v 3 := u16x0 (d9146 v h) b18 (neg2 b36) (neg2 b204) b199 (neg2 b51) (neg2 b168) (neg2 b41) b379 b351 b323 b89 (neg2 b158) (neg2 b5) (neg2 b2) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b57 : v 57 := u9x0 (d9152 v h) b20 (neg2 b17) b49 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b34 : v 34 := u5x1 h.g35.c4527 b18 b42 b50 b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b60 : v 60 := u9x8 (d9113 v h) (neg2 b204) b94 b299 b383 b355 b354 b382 b298
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b44 : ¬ v 44 := u4x1 h.g8.c731 (neg2 b41) (neg2 b57) (neg2 b60)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b235 : ¬ v 235 := u7x0 (d9144 v h) b293 b321 b349 b377 (neg2 b127) b43
  have b30 : v 30 := u18x0 (d9153 v h) b44 b306 b342 b314 b370 b315 b343 b371 b20 (neg2 b70) b305 (neg2 b17) (neg2 b41) b25 b240 b7 (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b189 : v 189 := u7x1 (d9148 v h) (neg2 b30) (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b163 : ¬ v 163 := u7x2 (d8945 v h) (neg2 b26) b272 b271 (neg2 b5) (neg2 b2) (neg2 b1)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b378 : ¬ v 378 := u3x0 h.g55.c7404 (neg2 b248) b46
  have b294 : ¬ v 294 := u3x0 h.g47.c6707 (neg2 b248) b46
  have b350 : ¬ v 350 := u3x0 h.g52.c7172 (neg2 b248) b46
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d9156 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 30 ∨ v 306 ∨ v 314 ∨ v 315 ∨ v 44 ∨ ¬ v 70 ∨ v 305 ∨ ¬ v 41 ∨ v 313 ∨ v 77 ∨ v 240 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u8x1 (d9150 v h) b44 b78 b30 (neg2 b41) b77 b7 (neg2 b1)
  have b46 : v 46 := u5x2 h.g42.c5687 b30 b132 (neg2 b212) b240
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d9157 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 17 ∨ v 49 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b199 : ¬ v 199 := u5x3 h.g37.c4793 b27 b132 b43 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : v 20 := u8x0 (d9155 v h) (neg2 b17) b49 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b235 : ¬ v 235 := u7x0 (d9144 v h) b293 b321 b349 b377 (neg2 b127) b43
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b3 : ¬ v 3 := u16x0 (d9146 v h) b18 (neg2 b36) (neg2 b204) b199 (neg2 b51) (neg2 b168) (neg2 b41) b379 b351 b323 b89 (neg2 b158) (neg2 b5) (neg2 b2) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b6 : v 6 := u17x0 (d9147 v h) b57 b230 (neg2 b127) b18 (neg2 b36) (neg2 b204) (neg2 b51) b43 b42 (neg2 b168) b379 b351 b323 b89 (neg2 b158) b50
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b248 : v 248 := u14x0 (d9156 v h) b30 b306 b314 b315 b44 (neg2 b70) b305 (neg2 b41) b313 b77 b240 b7 (neg2 b1)
  have b372 : ¬ v 372 := u3x0 h.g54.c7354 (neg2 b248) b30
  have b344 : ¬ v 344 := u3x0 h.g52.c7122 (neg2 b248) b30
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b11 : v 11 := u5x2 h.g10.c966 b7 b77 b79 b80
  have b54 : v 54 := u5x2 h.g20.c2673 b52 b77 b79 b80
  exact u4x4 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51) (neg2 b54)

theorem d9158 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 49 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b199 : ¬ v 199 := u5x3 h.g37.c4793 b27 b132 b43 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b3 : ¬ v 3 := u16x0 (d9146 v h) b18 (neg2 b36) (neg2 b204) b199 (neg2 b51) (neg2 b168) (neg2 b41) b379 b351 b323 b89 (neg2 b158) (neg2 b5) (neg2 b2) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b20 : v 20 := u8x0 (d9155 v h) (neg2 b17) b49 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u8x0 (d9157 v h) (neg2 b17) b49 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  exact u9x9 (d9113 v h) (neg2 b204) b94 b299 b383 b355 b354 b382 b298 b60

theorem d9159 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 94 ∨ v 383 ∨ v 355 ∨ ¬ v 60 ∨ v 382 ∨ v 354 ∨ v 93 ∨ v 189 ∨ ¬ v 271 ∨ ¬ v 36 ∨ v 225 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b62 : ¬ v 62 := u4x3 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b60)
  have b384 : ¬ v 384 := u3x0 h.g56.c7454 (neg2 b212) b62
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9160 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 41 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  exact u5x5 h.g41.c5365 b29 b132 b45 b53 b240

theorem d9161 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 60 ∨ v 382 ∨ v 354 ∨ v 93 ∨ ¬ v 244 ∨ ¬ v 37 ∨ v 189 ∨ ¬ v 271 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 225 ∨ ¬ v 168 ∨ v 153 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b212 : ¬ v 212 := u15x0 (d9159 v h) b94 b383 b355 (neg2 b60) b382 b354 b93 b189 (neg2 b271) (neg2 b36) b225 b153 (neg2 b26) (neg2 b2)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d9162 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 244 ∨ ¬ v 37 ∨ ¬ v 271 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 163 ∨ ¬ v 204 ∨ ¬ v 51 ∨ v 43 ∨ v 225 ∨ ¬ v 168 ∨ v 153 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b3 : v 3 := u18x0 (d9161 v h) (neg2 b60) b382 b354 b93 (neg2 b244) (neg2 b37) b189 (neg2 b271) (neg2 b18) (neg2 b20) (neg2 b36) b225 (neg2 b168) b153 (neg2 b158) (neg2 b26) (neg2 b2)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b52 : ¬ v 52 := u12x1 (d9135 v h) b57 b194 (neg2 b204) (neg2 b51) (neg2 b163) b6 b43 (neg2 b168) b7 (neg2 b5) (neg2 b1)
  have b230 : ¬ v 230 := u8x0 (d9132 v h) b52 b89 b379 b323 b351 (neg2 b168) b50
  have b35 : v 35 := u5x1 h.g37.c4763 b6 b43 b194 b230
  have b53 : ¬ v 53 := u4x3 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b51)
  have b325 : ¬ v 325 := u3x0 h.g50.c6964 (neg2 b244) b53
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9163 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 59 ∨ ¬ v 57 ∨ v 368 ∨ v 340 ∨ v 366 ∨ v 338 ∨ ¬ v 271 ∨ ¬ v 18 ∨ v 365 ∨ v 337 ∨ v 73 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b22 : ¬ v 22 := u4x1 h.g4.c375 (neg2 b18) (neg2 b26) (neg2 b30)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d9164 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b199 : ¬ v 199 := u5x3 h.g37.c4793 b27 b132 b43 b240
  have b204 : v 204 := u5x3 h.g37.c4790 b27 b132 b43 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b17 : ¬ v 17 := u7x0 (d9158 v h) b49 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b271 : v 271 := u7x3 (d8945 v h) (neg2 b26) b272 (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b9 : ¬ v 9 := u6x0 (d9160 v h) (neg2 b41) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b21 : ¬ v 21 := u4x1 h.g5.c411 (neg2 b20) (neg2 b36) (neg2 b37)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b340 : ¬ v 340 := u3x0 h.g51.c7088 (neg2 b244) b21
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  have b57 : v 57 := u22x0 (d9162 v h) (neg2 b244) (neg2 b37) (neg2 b271) (neg2 b18) (neg2 b20) (neg2 b163) (neg2 b204) (neg2 b51) b43 b225 (neg2 b168) b153 b379 b351 b323 b89 (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b212 : ¬ v 212 := u15x0 (d9163 v h) b59 (neg2 b57) b368 b340 b366 b338 (neg2 b271) (neg2 b18) b365 b337 b73 b43 (neg2 b41) (neg2 b26)
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b167 : v 167 := u5x4 h.g26.c3556 (neg2 b168) b164 b165 b166
  have b68 : ¬ v 68 := u3x1 h.g26.c3549 (neg2 b167) b7
  have b80 : ¬ v 80 := u3x1 h.g26.c3552 (neg2 b167) b28
  have b66 : v 66 := u5x2 h.g12.c1331 b17 b21 (neg2 b75) b68
  exact u5x5 h.g10.c957 b7 b77 (neg2 b66) b79 b80

theorem d9165 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 89 ∨ v 52 ∨ v 90 ∨ ¬ v 199 ∨ v 19 ∨ v 51 ∨ ¬ v 49 ∨ v 77 ∨ v 27 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b54 : v 54 := u5x2 h.g20.c2674 b52 b77 b79 (neg2 b92)
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d9166 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 113 ∨ v 52 ∨ v 90 ∨ ¬ v 199 ∨ v 19 ∨ v 17 ∨ v 51 ∨ ¬ v 49 ∨ v 25 ∨ v 27 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b107 : ¬ v 107 := u12x0 (d9165 v h) b89 b52 b90 (neg2 b199) b19 b51 (neg2 b49) b77 b27 b7 (neg2 b1)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b91 : ¬ v 91 := u3x1 h.g22.c3182 (neg2 b111) b52
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b55 : v 55 := u5x3 h.g20.c2662 b52 b77 b78 (neg2 b92)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d9167 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 36 ∨ v 57 ∨ ¬ v 204 ∨ v 266 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b89 : v 89 := u13x0 (d9166 v h) b113 b52 b90 (neg2 b199) b19 b17 b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  have b101 : ¬ v 101 := u3x0 h.g22.c3100 (neg2 b89) b50
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b54 : v 54 := u5x2 h.g20.c2700 b52 (neg2 b89) b79 b80
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d9168 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 356 ∨ v 328 ∨ v 384 ∨ v 57 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9169 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 199 ∨ v 18 ∨ ¬ v 36 ∨ ¬ v 60 ∨ v 42 ∨ ¬ v 168 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 77 ∨ v 27 ∨ ¬ v 26 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b28 : ¬ v 28 := u4x1 h.g7.c597 (neg2 b26) (neg2 b58) (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g8.c681 (neg2 b36) (neg2 b58) (neg2 b60)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9170 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 58 ∨ ¬ v 199 ∨ v 57 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d9171 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 36 ∨ v 57 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u6x0 (d9164 v h) (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b18 : ¬ v 18 := u13x0 (d9167 v h) (neg2 b36) b57 (neg2 b204) b266 b41 (neg2 b168) (neg2 b49) (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b58 : ¬ v 58 := u14x0 (d9169 v h) (neg2 b199) b18 (neg2 b36) (neg2 b60) b42 (neg2 b168) b369 b341 b313 b77 b27 (neg2 b26) b50
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b89 : v 89 := u13x0 (d9166 v h) b113 b52 b90 (neg2 b199) b19 b17 b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  have b101 : ¬ v 101 := u3x0 h.g22.c3100 (neg2 b89) b50
  have b297 : v 297 := u4x3 h.g48.c6735 (neg2 b89) b295 b296
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b244 : v 244 := u2x1 h.g48.c6727 (neg2 b297)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u5x5 h.g39.c5153 b9 b37 b153 b189 (neg2 b244)

theorem d9172 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 124 ∨ v 89 ∨ v 52 ∨ v 123 ∨ ¬ v 127 ∨ v 90 ∨ v 51 ∨ v 77 ∨ v 27 ∨ v 109 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b92 : ¬ v 92 := u9x0 (d9123 v h) b124 b78 b77 b52 b123 b27 (neg2 b127) b51
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b111 : ¬ v 111 := u3x0 h.g22.c3182 (neg2 b91) b52
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d9173 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 265 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : v 21 := u3x2 h.g45.c6467 (neg2 b265) (neg2 b136)
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17) (neg2 b21)

theorem d9174 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 276 ∨ v 20 ∨ v 342 ∨ v 370 ∨ v 343 ∨ v 371 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d9175 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 110 ∨ v 106 ∨ v 109 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b111 : ¬ v 111 := u3x0 (d7535 v h) b102 b106
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d9176 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 17 ∨ ¬ v 36 ∨ v 57 ∨ ¬ v 204 ∨ v 266 ∨ v 42 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b18 : ¬ v 18 := u13x0 (d9167 v h) (neg2 b36) b57 (neg2 b204) b266 b41 (neg2 b168) (neg2 b49) (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b34 : v 34 := u5x1 h.g35.c4527 b18 b42 b50 b58
  have b122 : ¬ v 122 := u5x1 h.g35.c4500 b18 b42 b50 b58
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b267 : ¬ v 267 := u3x0 h.g45.c6482 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b248 : ¬ v 248 := u12x0 (d9174 v h) (neg2 b276) b20 b342 b370 b343 b371 (neg2 b17) (neg2 b26) b7 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b89 : v 89 := u11x2 (d9172 v h) b78 b124 b52 b123 (neg2 b127) b90 b51 b77 b27 b109
  have b92 : ¬ v 92 := u9x0 (d9123 v h) b124 b78 b77 b52 b123 b27 (neg2 b127) b51
  have b105 : ¬ v 105 := u3x0 h.g22.c3133 (neg2 b89) b51
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  exact u2x2 h.g29.c3772 (neg2 b202) b91

theorem d9177 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 57 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : v 49 := u6x0 (d9164 v h) (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u13x0 (d9167 v h) (neg2 b36) b57 (neg2 b204) b266 b41 (neg2 b168) (neg2 b49) (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u8x0 (d9171 v h) (neg2 b36) b57 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u15x0 (d9176 v h) (neg2 b17) (neg2 b36) b57 (neg2 b204) b266 b42 b41 (neg2 b168) (neg2 b49) (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b28 : ¬ v 28 := u4x1 h.g7.c597 (neg2 b26) (neg2 b58) (neg2 b60)
  have b34 : ¬ v 34 := u4x0 h.g8.c681 (neg2 b36) (neg2 b58) (neg2 b60)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9178 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 371 ∨ v 343 ∨ v 315 ∨ v 344 ∨ v 372 ∨ v 316 ∨ v 36 ∨ ¬ v 168 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g16.c2005 b36 b77 b78 b79 b80

theorem d9179 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 34 ∨ v 344 ∨ v 372 ∨ v 316 ∨ v 36 ∨ v 57 ∨ ¬ v 204 ∨ v 41 ∨ ¬ v 168 ∨ v 163 ∨ v 25 ∨ v 27 ∨ ¬ v 26 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b28 : v 28 := u10x0 (d9178 v h) b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25
  have b18 : ¬ v 18 := u4x0 h.g4.c373 (neg2 b20) (neg2 b26) (neg2 b28)
  have b58 : ¬ v 58 := u4x2 h.g7.c597 (neg2 b26) (neg2 b28) (neg2 b60)
  exact u5x5 h.g35.c4509 b18 b34 b163 b50 b58

theorem d9180 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b49 : v 49 := u6x0 (d9164 v h) (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u7x0 (d9177 v h) b57 (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b33 : v 33 := u6x1 (d9120 v h) b36 b189 (neg2 b204) (neg2 b168) b7
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b17 : v 17 := u15x0 (d9179 v h) b34 b344 b372 b316 b36 b57 (neg2 b204) b41 (neg2 b168) b163 b25 b27 (neg2 b26) b50
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  exact u9x9 (d8894 v h) (neg2 b168) b374 b346 b318 b81 b375 b347 b319 b36

theorem d9181 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 89 ∨ v 52 ∨ v 78 ∨ ¬ v 49 ∨ v 77 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : v 56 := u5x4 h.g20.c2684 b52 (neg2 b89) b78 b79
  have b15 : v 15 := u5x4 h.g10.c950 b7 b77 b78 b79
  exact u4x4 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49) (neg2 b56)

theorem d9182 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 165 ∨ v 114 ∨ v 78 ∨ v 28 ∨ v 19 ∨ ¬ v 36 ∨ ¬ v 199 ∨ v 90 ∨ v 17 ∨ ¬ v 57 ∨ v 41 ∨ ¬ v 168 ∨ v 51 ∨ ¬ v 49 ∨ v 25 ∨ v 27 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b52 : ¬ v 52 := u4x1 h.g9.c759 (neg2 b49) (neg2 b57) (neg2 b60)
  have b33 : ¬ v 33 := u4x0 h.g8.c675 (neg2 b36) (neg2 b57) (neg2 b60)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b89 : v 89 := u13x0 (d9166 v h) b113 b52 b90 (neg2 b199) b19 b17 b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  have b79 : v 79 := u8x0 (d9181 v h) (neg2 b89) b52 b78 (neg2 b49) b77 b7 (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b167 : v 167 := u5x4 h.g26.c3556 (neg2 b168) b164 b165 b166
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g26.c3548 (neg2 b167) b88

theorem d9184 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 60 ∨ v 78 ∨ ¬ v 57 ∨ v 77 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : v 15 := u5x4 h.g10.c950 b7 b77 b78 b79
  have b64 : v 64 := u5x4 h.g21.c2982 b60 b77 b78 b79
  exact u4x4 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57) (neg2 b64)

theorem d9185 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 78 ∨ v 28 ∨ v 19 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 199 ∨ v 90 ∨ v 17 ∨ ¬ v 57 ∨ ¬ v 204 ∨ v 42 ∨ v 41 ∨ ¬ v 168 ∨ ¬ v 43 ∨ v 51 ∨ ¬ v 49 ∨ v 25 ∨ v 27 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b60 : ¬ v 60 := u19x0 (d9182 v h) b165 b114 b78 b28 b19 (neg2 b36) (neg2 b199) b90 b17 (neg2 b57) b41 (neg2 b168) b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  have b79 : v 79 := u7x0 (d9184 v h) b60 b78 (neg2 b57) b77 b7 (neg2 b1)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b167 : v 167 := u5x4 h.g26.c3556 (neg2 b168) b164 b165 b166
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b88 : v 88 := u2x1 h.g26.c3548 (neg2 b167)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  exact u3x3 h.g29.c3786 (neg2 b203) (neg2 b88) b44

theorem d9186 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 28 ∨ v 19 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 199 ∨ v 17 ∨ ¬ v 57 ∨ ¬ v 204 ∨ v 42 ∨ ¬ v 168 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 25 ∨ v 27 ∨ v 50 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u21x0 (d9185 v h) b78 b28 b19 (neg2 b36) (neg2 b8) (neg2 b199) b90 b17 (neg2 b57) (neg2 b204) b42 b41 (neg2 b168) (neg2 b43) b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b79 : v 79 := u7x0 (d9184 v h) b60 b78 (neg2 b57) b77 b7 (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b89 : v 89 := u13x0 (d9166 v h) b113 b52 b90 (neg2 b199) b19 b17 b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : ¬ v 101 := u3x0 h.g22.c3100 (neg2 b89) b50
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  exact u2x2 (d7933 v h) b101 b102

theorem d9187 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 49 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d9188 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 199 ∨ v 17 ∨ v 11 ∨ ¬ v 57 ∨ ¬ v 204 ∨ ¬ v 168 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b78 : v 78 := u19x0 (d9186 v h) b28 b19 (neg2 b36) (neg2 b8) (neg2 b199) b17 (neg2 b57) (neg2 b204) b42 (neg2 b168) (neg2 b43) (neg2 b49) b25 b27 b50 b7 (neg2 b5) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b80 : v 80 := u5x4 h.g10.c966 b7 b77 b11 b79
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  exact u3x3 h.g29.c3784 (neg2 b203) (neg2 b80) b28

theorem d9189 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 94 ∨ v 300 ∨ v 356 ∨ v 384 ∨ v 299 ∨ v 383 ∨ v 355 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

end Cached8101.EightSquare
