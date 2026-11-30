import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup16

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13113 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 67 ∨ v 24 ∨ ¬ v 17 ∨ v 368 ∨ v 233 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 72 ∨ v 58 ∨ v 365 ∨ v 234 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b56 : v 56 := u5x3 h.g44.c6250 b24 b127 (neg2 b184) b235
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b50 : v 50 := u5x3 h.g34.c4428 b2 b34 b153 b58
  exact u4x4 h.g3.c321 (neg2 b4) (neg2 b16) (neg2 b50) (neg2 b56)

theorem d13114 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 72 ∨ v 156 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d13115 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 4 ∨ ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 72 ∨ v 58 ∨ v 234 ∨ ¬ v 64 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b163 : ¬ v 163 := u3x1 h.g54.c7302 (neg2 b366) b19
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b3 : ¬ v 3 := u4x0 h.g4.c343 (neg2 b16) (neg2 b57) (neg2 b64)
  have b24 : ¬ v 24 := u4x3 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b18)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b17 : ¬ v 17 := u16x3 (d13113 v h) (neg2 b4) b67 b24 b368 b233 (neg2 b9) (neg2 b18) (neg2 b6) (neg2 b72) b58 b365 b234 (neg2 b76) b59 (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  exact u4x4 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18) (neg2 b21)

theorem d13116 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u2x1 (d7954 v h) (neg2 b195)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b56 : ¬ v 56 := u4x1 h.g9.c763 (neg2 b49) (neg2 b57) (neg2 b64)
  exact u5x5 h.g19.c2621 b51 (neg2 b89) b54 b75 b56

theorem d13117 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 5 ∨ v 15 ∨ ¬ v 64 ∨ ¬ v 76 ∨ v 59 ∨ v 71 ∨ v 156 ∨ v 62 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b90 : ¬ v 90 := u4x0 (d12750 v h) b101 (neg2 b106) (neg2 b19)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b58 : v 58 := u5x0 h.g20.c2836 b69 b62 b71 b72
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  exact u7x7 (d8699 v h) b68 b67 b66 b41 b17 (neg2 b43) (neg2 b19)

theorem d13118 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 3 ∨ v 12 ∨ ¬ v 90 ∨ v 56 ∨ ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  have b225 : ¬ v 225 := u3x1 h.g50.c6960 (neg2 b325) b49
  have b40 : v 40 := u5x1 h.g44.c6133 b15 b153 b56 b225
  have b33 : ¬ v 33 := u4x0 h.g8.c679 (neg2 b40) (neg2 b57) (neg2 b64)
  have b34 : ¬ v 34 := u4x0 h.g8.c685 (neg2 b40) (neg2 b58) (neg2 b64)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d13119 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 56 ∨ ¬ v 5 ∨ v 59 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b6 : v 6 := u3x2 h.g28.c3733 (neg2 b196) (neg2 b70)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b58 : ¬ v 58 := u9x0 (d13118 v h) b3 b12 (neg2 b90) b56 (neg2 b64) (neg2 b57) (neg2 b11) (neg2 b1)
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  have b73 : ¬ v 73 := u13x0 (d13112 v h) b58 b357 b253 b96 (neg2 b76) b59 b71 b156 (neg2 b57) (neg2 b11) b107 (neg2 b1)
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b51 : v 51 := u5x0 h.g19.c2585 b73 (neg2 b90) b75 b56
  exact u4x4 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d13120 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 95 ∨ v 59 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  have b73 : ¬ v 73 := u13x0 (d13112 v h) b58 b357 b253 b96 (neg2 b76) b59 b71 b156 (neg2 b57) (neg2 b11) b107 (neg2 b1)
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  exact u13x13 (d13115 v h) (neg2 b136) (neg2 b4) (neg2 b74) (neg2 b6) (neg2 b72) b58 b234 (neg2 b64) (neg2 b76) b59 (neg2 b57) b61 (neg2 b1)

theorem d13121 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 218 ∨ ¬ v 6 ∨ v 255 ∨ ¬ v 5 ∨ v 15 ∨ ¬ v 76 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b367 : v 367 := u5x3 h.g54.c7323 (neg2 b76) b365 b366 b368
  have b19 : v 19 := u3x2 h.g54.c7310 (neg2 b367) (neg2 b199)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  exact u5x5 h.g12.c1347 b17 b21 b22 b67 (neg2 b76)

theorem d13122 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 58 ∨ v 255 ∨ v 183 ∨ v 56 ∨ ¬ v 5 ∨ ¬ v 64 ∨ ¬ v 76 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b90 : ¬ v 90 := u9x3 (d13118 v h) (neg2 b58) b3 b12 b56 (neg2 b64) (neg2 b57) (neg2 b11) (neg2 b1)
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b16 : v 16 := u9x0 (d13121 v h) b218 (neg2 b6) b255 (neg2 b5) b15 (neg2 b76) (neg2 b11) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g4.c349 (neg2 b16) (neg2 b58) (neg2 b64)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b18 : v 18 := u3x2 h.g26.c3485 (neg2 b157) (neg2 b76)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b367 : v 367 := u5x3 h.g54.c7323 (neg2 b76) b365 b366 b368
  exact u3x3 h.g54.c7310 (neg2 b367) (neg2 b199) b19

theorem d13123 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 5 ∨ v 59 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b198 : ¬ v 198 := u11x0 (d13117 v h) (neg2 b5) b15 (neg2 b64) (neg2 b76) b59 b71 b156 b62 b107 (neg2 b1)
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u10x0 (d13119 v h) b56 (neg2 b5) b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b183 : ¬ v 183 := u3x0 h.g27.c3654 (neg2 b91) b56
  have b255 : ¬ v 255 := u3x0 h.g33.c4119 (neg2 b91) b56
  have b58 : v 58 := u9x0 (d13120 v h) b95 b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b6 : ¬ v 6 := u13x0 (d13122 v h) (neg2 b58) b255 b183 b56 (neg2 b5) (neg2 b64) (neg2 b76) b156 (neg2 b57) (neg2 b11) b107 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  exact u5x5 h.g12.c1401 b18 (neg2 b73) b22 b71 (neg2 b76)

theorem d13124 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 230 ∨ ¬ v 58 ∨ v 49 ∨ ¬ v 5 ∨ v 59 ∨ v 71 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  exact u5x5 h.g12.c1400 b18 (neg2 b73) b22 b71 b72

theorem d13125 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 56 ∨ ¬ v 5 ∨ v 195 ∨ ¬ v 64 ∨ ¬ v 76 ∨ v 59 ∨ v 71 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b49 : ¬ v 49 := u4x0 h.g9.c763 (neg2 b56) (neg2 b57) (neg2 b64)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b198 : ¬ v 198 := u11x0 (d13117 v h) (neg2 b5) b15 (neg2 b64) (neg2 b76) b59 b71 b156 b62 b107 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 h.g9.c769 (neg2 b56) (neg2 b58) (neg2 b64)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b6 : v 6 := u12x0 (d13124 v h) b230 (neg2 b58) b49 (neg2 b5) b59 b71 b156 (neg2 b57) (neg2 b11) b107 (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b16 : v 16 := u9x0 (d13121 v h) b218 (neg2 b6) b255 (neg2 b5) b15 (neg2 b76) (neg2 b11) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b4 : ¬ v 4 := u4x0 h.g4.c349 (neg2 b16) (neg2 b58) (neg2 b64)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d13126 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 59 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u11x0 (d13117 v h) (neg2 b5) b15 (neg2 b64) (neg2 b76) b59 b71 b156 b62 b107 (neg2 b1)
  have b56 : v 56 := u9x0 (d13123 v h) (neg2 b5) b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u13x0 (d13125 v h) (neg2 b56) (neg2 b5) b195 (neg2 b64) (neg2 b76) b59 b71 b156 (neg2 b57) (neg2 b11) b107 (neg2 b1)
  have b73 : ¬ v 73 := u13x0 (d13112 v h) b58 b357 b253 b96 (neg2 b76) b59 b71 b156 (neg2 b57) (neg2 b11) b107 (neg2 b1)
  have b95 : v 95 := u9x1 (d13120 v h) b58 b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  exact u4x4 (d12750 v h) (neg2 b90) b101 (neg2 b106) (neg2 b19)

theorem d13127 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : ¬ v 5 := u8x0 (d13126 v h) b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b74 : v 74 := u4x1 (d7873 v h) b75 b15 b5
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  have b95 : v 95 := u9x1 (d13120 v h) b58 b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13128 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 6 ∨ v 5 ∨ ¬ v 76 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d13129 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 106 ∨ ¬ v 74 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  exact u4x4 (d12750 v h) (neg2 b90) b101 (neg2 b106) (neg2 b19)

theorem d13130 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 68 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 6 ∨ v 5 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b3 : v 3 := u5x0 h.g10.c1084 b10 b66 b67 b68
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d13131 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u8x0 (d13126 v h) b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b74 : v 74 := u4x1 (d7873 v h) b75 b15 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b58 : v 58 := u8x0 (d13127 v h) b59 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b19 : ¬ v 19 := u7x0 (d13130 v h) b68 (neg2 b21) b67 (neg2 b6) b5 b66
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b184 : v 184 := u2x1 h.g54.c7299 (neg2 b366)
  have b163 : ¬ v 163 := u3x1 h.g54.c7302 (neg2 b366) b19
  have b56 : v 56 := u5x3 h.g44.c6250 b24 b127 (neg2 b184) b235
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  exact u4x4 h.g9.c763 (neg2 b49) (neg2 b56) (neg2 b57) (neg2 b64)

theorem d13132 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 17 ∨ ¬ v 197 ∨ ¬ v 76 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 74 ∨ ¬ v 59 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b115 : v 115 := u11x4 (d13098 v h) (neg2 b76) b19 b17 (neg2 b10) (neg2 b6) (neg2 b59) (neg2 b74) b68 (neg2 b57) (neg2 b1)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g28.c3744 (neg2 b197) (neg2 b83)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d13133 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 106 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr z))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d13134 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 19 ∨ v 68 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 74 ∨ ¬ v 59 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b17 : v 17 := u10x1 (d13132 v h) b68 (neg2 b197) (neg2 b76) b19 (neg2 b6) (neg2 b74) (neg2 b59) (neg2 b57) (neg2 b1)
  have b33 : ¬ v 33 := u11x0 (d13103 v h) b67 (neg2 b17) (neg2 b10) b3 (neg2 b59) (neg2 b18) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b115 : v 115 := u11x3 (d13104 v h) (neg2 b76) (neg2 b17) (neg2 b10) b3 (neg2 b59) (neg2 b74) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3744 (neg2 b197) (neg2 b83) b35

theorem d13135 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 15 ∨ v 68 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 71 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  have b64 : v 64 := u5x4 h.g21.c2892 b58 b61 b62 b71
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b33 : ¬ v 33 := u11x0 (d13103 v h) b67 (neg2 b17) (neg2 b10) b3 (neg2 b59) (neg2 b18) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d13136 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 33 ∨ v 17 ∨ v 68 ∨ v 3 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b34 : ¬ v 34 := u7x3 (d8403 v h) b68 b33 b66 (neg2 b18) b17 b67
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d13137 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 76 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b59 : v 59 := u7x0 (d13131 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : ¬ v 33 := u7x0 (d13099 v h) b76 b73 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b67 : v 67 := u9x0 (d13136 v h) b33 b17 b68 b3 (neg2 b18) (neg2 b6) b5 (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  have b34 : v 34 := u5x2 (d10437 v h) b33 b41 b3 b2
  have b4 : ¬ v 4 := u8x1 (d10738 v h) (neg2 b6) b5 b41 (neg2 b34) b153 b3 (neg2 b199)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d13138 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 68 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 71 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b15 : v 15 := u12x1 (d13135 v h) (neg2 b17) b68 (neg2 b18) (neg2 b6) (neg2 b59) b71 b156 (neg2 b57) b61 (neg2 b11) (neg2 b1)
  have b64 : v 64 := u5x4 h.g21.c2892 b58 b61 b62 b71
  exact u4x4 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57) (neg2 b64)

theorem d13139 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u7x0 (d13110 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b59 : v 59 := u7x0 (d13131 v h) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b17 : ¬ v 17 := u11x0 (d13138 v h) b68 (neg2 b18) (neg2 b6) (neg2 b59) b71 b156 (neg2 b57) b61 (neg2 b11) (neg2 b1)
  have b76 : v 76 := u8x1 (d13137 v h) b17 b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b19 : v 19 := u10x1 (d13134 v h) (neg2 b76) b68 b196 (neg2 b6) (neg2 b74) (neg2 b59) (neg2 b57) (neg2 b11) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  exact u4x4 (d13114 v h) b4 (neg2 b72) b156 b2

theorem d13140 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 59 ∨ v 68 ∨ ¬ v 6 ∨ v 67 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b33 : v 33 := u9x1 (d13136 v h) b67 b17 b68 b3 (neg2 b18) (neg2 b6) b5 (neg2 b1)
  have b19 : ¬ v 19 := u7x0 (d13130 v h) b68 (neg2 b21) b67 (neg2 b6) b5 b66
  have b76 : v 76 := u7x1 (d13099 v h) (neg2 b33) b73 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  exact u10x10 (d13134 v h) (neg2 b76) b19 b68 b196 (neg2 b6) (neg2 b74) (neg2 b59) (neg2 b57) (neg2 b11) (neg2 b1)

theorem d13141 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 68 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b17 : v 17 := u9x0 (d13140 v h) (neg2 b59) b68 (neg2 b6) b67 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b33 : ¬ v 33 := u11x0 (d13103 v h) b67 (neg2 b17) (neg2 b10) b3 (neg2 b59) (neg2 b18) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b71 : ¬ v 71 := u8x4 (d13105 v h) b33 (neg2 b17) (neg2 b59) (neg2 b74) b62 (neg2 b57) (neg2 b1)
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b64 : v 64 := u5x4 h.g21.c2892 b58 b61 b62 b71
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b163 : ¬ v 163 := u7x6 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b220 : ¬ v 220 := u5x3 h.g44.c6238 b24 b127 b163 b235
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d13142 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 17 ∨ v 68 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u8x0 (d13141 v h) b68 (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b71 : ¬ v 71 := u9x3 (d13097 v h) b59 (neg2 b74) b68 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b4 : ¬ v 4 := u13x1 (d13115 v h) (neg2 b136) (neg2 b74) (neg2 b6) (neg2 b72) b58 b234 (neg2 b64) (neg2 b76) b59 (neg2 b57) b61 (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b220 : v 220 := u2x1 h.g54.c7274 (neg2 b363)
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b45 : v 45 := u3x2 h.g24.c3338 (neg2 b134) (neg2 b87)
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b40 : v 40 := u3x2 h.g30.c3885 (neg2 b219) (neg2 b83)
  have b48 : v 48 := u3x2 h.g30.c3886 (neg2 b219) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b37 : ¬ v 37 := u4x0 h.g7.c641 (neg2 b40) (neg2 b45) (neg2 b48)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13143 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 93 ∨ v 96 ∨ ¬ v 156 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d13144 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 68 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u8x0 (d13141 v h) b68 (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b74 : ¬ v 74 := u9x0 (d13142 v h) (neg2 b17) b68 (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u4x3 (d7873 v h) b75 b74 b15
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b10 : v 10 := u5x1 h.g10.c1102 b3 b12 b67 b68
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b256 : v 256 := u2x1 h.g54.c7315 (neg2 b368)
  exact u3x3 h.g47.c6626 (neg2 b284) (neg2 b256) b24

theorem d13145 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 21 ∨ ¬ v 76 ∨ v 68 ∨ ¬ v 6 ∨ v 67 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  have b5 : v 5 := u7x4 (d13128 v h) (neg2 b198) (neg2 b21) b67 (neg2 b6) (neg2 b76) b66
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  exact u5x5 h.g10.c1084 b3 b10 b66 b67 b68

theorem d13146 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u8x0 (d13141 v h) b68 (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b17 : ¬ v 17 := u8x0 (d13144 v h) b68 (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b198 : ¬ v 198 := u7x0 (d13145 v h) (neg2 b21) (neg2 b76) b68 (neg2 b6) b67 (neg2 b1)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b49 : v 49 := u5x0 h.g19.c2469 b53 b66 (neg2 b91) b68
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b56 : ¬ v 56 := u4x1 h.g9.c763 (neg2 b49) (neg2 b57) (neg2 b64)
  have b51 : v 51 := u5x0 h.g19.c2594 b73 b54 b75 b56
  have b52 : v 52 := u5x0 h.g20.c2732 b53 b54 (neg2 b91) b56
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  have b7 : ¬ v 7 := u4x1 h.g1.c143 (neg2 b1) (neg2 b49) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c322 (neg2 b6) (neg2 b51) (neg2 b52)
  have b44 : ¬ v 44 := u4x1 h.g8.c714 (neg2 b43) (neg2 b51) (neg2 b52)
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b204 : v 204 := u5x3 (d10750 v h) (neg2 b34) b3 b7 (neg2 b1)
  exact u5x5 h.g38.c4956 b8 b122 b44 (neg2 b204) b230

theorem d13147 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 3 ∨ v 94 ∨ v 15 ∨ ¬ v 68 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b5 : v 5 := u3x2 h.g53.c7244 (neg2 b359) (neg2 b199)
  have b41 : ¬ v 41 := u7x1 (d10065 v h) (neg2 b11) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  exact u5x5 h.g33.c4140 b3 b122 b41 b194 b230

theorem d13148 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 106 ∨ ¬ v 21 ∨ v 195 ∨ v 15 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b95 : v 95 := u8x0 (d13147 v h) b3 b94 b15 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b206 : ¬ v 206 := u3x0 h.g29.c3804 (neg2 b95) b61
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  have b5 : v 5 := u3x2 h.g29.c3748 (neg2 b198) (neg2 b68)
  have b90 : ¬ v 90 := u4x0 (d12750 v h) b101 (neg2 b106) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b41 : ¬ v 41 := u7x1 (d10065 v h) (neg2 b11) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  exact u5x5 h.g33.c4140 b3 b122 b41 b194 b230

theorem d13149 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 195 ∨ v 15 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 67 ∨ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b3 : v 3 := u12x0 (d13148 v h) (neg2 b106) (neg2 b21) b195 b15 (neg2 b76) b59 (neg2 b68) (neg2 b6) b61 (neg2 b11) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  exact u2x2 h.g33.c4112 (neg2 b255) b95

theorem d13150 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 64 ∨ ¬ v 68 ∨ ¬ v 6 ∨ ¬ v 156 ∨ ¬ v 57 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b74 : v 74 := u4x1 (d7873 v h) b75 b15 b5
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  exact u2x2 h.g33.c4112 (neg2 b255) b95

theorem d13151 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 69 ∨ v 22 ∨ ¬ v 17 ∨ v 247 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 107 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b71 : v 71 := u5x3 h.g12.c1374 b18 b69 b22 (neg2 b76)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d13152 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : v 68 := u7x0 (d13146 v h) (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b17 : v 17 := u12x0 (d13149 v h) b195 b15 (neg2 b76) b59 (neg2 b68) (neg2 b6) b67 b61 (neg2 b11) b107 (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b3 : ¬ v 3 := u9x0 (d13150 v h) (neg2 b17) (neg2 b64) (neg2 b68) (neg2 b6) (neg2 b156) (neg2 b57) b75 (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b94 : ¬ v 94 := u12x0 (d13151 v h) b69 b22 (neg2 b17) b247 (neg2 b76) b59 (neg2 b6) (neg2 b57) (neg2 b11) b107 b2
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b95 : v 95 := u8x0 (d13147 v h) b3 b94 b15 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b71 : v 71 := u5x3 h.g12.c1374 b18 b69 b22 (neg2 b76)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b16 : v 16 := u7x0 (d13093 v h) b254 b253 b217 b148 (neg2 b71) b2
  exact u4x4 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58) (neg2 b64)

theorem d13153 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 41 ∨ ¬ v 43 ∨ v 3 ∨ v 5 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d13154 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u7x0 (d13146 v h) (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b59 : v 59 := u7x0 (d13152 v h) (neg2 b6) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u4x1 (d7872 v h) b75 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u8x0 (d13153 v h) b41 (neg2 b43) b3 b5 (neg2 b59) (neg2 b6) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b15 : v 15 := u8x3 (d13147 v h) b95 b3 b94 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b71 : v 71 := u5x3 h.g21.c2892 b58 b61 b62 b64
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  exact u8x8 (d10738 v h) (neg2 b6) (neg2 b4) b5 b41 (neg2 b34) b153 b3 (neg2 b199)

theorem d13155 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b156 : v 156 := u6x0 (d13139 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d13154 v h) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u6x0 (d13116 v h) (neg2 b64) (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b71 : v 71 := u5x3 h.g12.c1374 b18 b69 b22 (neg2 b76)
  exact u3x3 h.g28.c3741 (neg2 b197) (neg2 b71) b6

theorem d13156 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 156 ∨ v 6 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b76 : v 76 := u5x4 h.g21.c2962 b59 b61 (neg2 b94) b75
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b18 : v 18 := u5x0 h.g12.c1401 (neg2 b73) b22 b71 (neg2 b76)
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b12 : v 12 := u4x2 (d11657 v h) (neg2 b176) b22 b6
  have b3 : v 3 := u5x0 h.g33.c4148 b122 b41 b49 b57
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d13157 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 6 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b197 : ¬ v 197 := u8x0 (d13156 v h) (neg2 b156) b6 b59 b61 (neg2 b11) b75 (neg2 b1)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b74 : v 74 := u5x2 h.g21.c2953 b59 b61 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2971 b59 b61 b75 b76
  have b94 : ¬ v 94 := u5x2 h.g21.c2962 b59 b61 b75 b76
  have b42 : v 42 := u5x0 h.g17.c2189 b69 b46 (neg2 b87) b72
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b15 : ¬ v 15 := u4x1 h.g2.c195 (neg2 b11) (neg2 b62) (neg2 b64)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d13158 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 156 ∨ v 19 ∨ v 41 ∨ v 6 ∨ ¬ v 58 ∨ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b74 : v 74 := u5x2 h.g21.c2953 b59 b61 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2971 b59 b61 b75 b76
  have b94 : ¬ v 94 := u5x2 h.g21.c2962 b59 b61 b75 b76
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b64 : v 64 := u5x4 h.g20.c2796 b57 b61 b66 (neg2 b95)
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b15 : ¬ v 15 := u4x1 h.g2.c195 (neg2 b11) (neg2 b62) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  exact u5x5 h.g17.c2143 b41 b45 b66 b67 b48

theorem d13160 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 16 ∨ v 13 ∨ ¬ v 63 ∨ ¬ v 74 ∨ ¬ v 17 ∨ v 41 ∨ v 153 ∨ ¬ v 58 ∨ v 57 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b182 : v 182 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b86 : v 86 := u2x1 h.g27.c3640 (neg2 b182)
  have b24 : v 24 := u3x2 h.g27.c3643 (neg2 b182) (neg2 b74)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b4 : ¬ v 4 := u4x0 h.g2.c209 (neg2 b16) (neg2 b18) (neg2 b24)
  have b3 : ¬ v 3 := u4x0 h.g2.c203 (neg2 b16) (neg2 b17) (neg2 b24)
  have b47 : ¬ v 47 := u4x1 h.g8.c740 (neg2 b42) (neg2 b58) (neg2 b63)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b39 : v 39 := u5x1 h.g43.c5820 b13 b47 b189 b225
  have b34 : v 34 := u5x1 h.g34.c4423 b2 b153 (neg2 b194) b225
  exact u4x4 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58) (neg2 b63)

theorem d13161 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 95 ∨ ¬ v 91 ∨ v 41 ∨ v 6 ∨ v 153 ∨ ¬ v 58 ∨ v 384 ∨ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b74 : v 74 := u5x2 h.g21.c2953 b59 b61 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2971 b59 b61 b75 b76
  have b94 : ¬ v 94 := u5x2 h.g21.c2962 b59 b61 b75 b76
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b383 : v 383 := u4x2 h.g56.c7456 (neg2 b96) b382 b384
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b184 : v 184 := u2x1 h.g56.c7440 (neg2 b383)
  have b13 : ¬ v 13 := u4x1 h.g2.c194 (neg2 b11) (neg2 b62) (neg2 b63)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b182 : ¬ v 182 := u11x0 (d13160 v h) (neg2 b16) b13 (neg2 b63) (neg2 b74) (neg2 b17) b41 b153 (neg2 b58) b57 b2
  have b183 : v 183 := u4x3 h.g28.c3656 (neg2 b184) b181 b182
  have b56 : v 56 := u3x2 h.g27.c3654 (neg2 b183) (neg2 b91)
  have b15 : v 15 := u3x2 h.g27.c3649 (neg2 b183) (neg2 b67)
  have b51 : ¬ v 51 := u4x2 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b56)
  have b54 : ¬ v 54 := u4x2 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b56)
  have b53 : ¬ v 53 := u4x2 h.g4.c333 (neg2 b10) (neg2 b16) (neg2 b56)
  exact u5x5 h.g20.c2646 b51 b53 b54 b75 b76

theorem d13162 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 74 ∨ ¬ v 62 ∨ ¬ v 18 ∨ ¬ v 76 ∨ ¬ v 58 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c194 (neg2 b11) (neg2 b62) (neg2 b63)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  exact u6x6 (d11585 v h) (neg2 b74) b13 b215 b179 b251 b23

theorem d13163 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 62 ∨ v 95 ∨ v 156 ∨ ¬ v 58 ∨ v 328 ∨ v 57 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  exact u3x3 (d12730 v h) (neg2 b176) b12 b261

theorem d13164 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 6 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b156 : ¬ v 156 := u7x0 (d13157 v h) b6 b59 b61 (neg2 b11) b75 (neg2 b1)
  have b198 : ¬ v 198 := u12x0 (d13158 v h) b156 b19 b41 b6 (neg2 b58) b59 b57 b61 (neg2 b11) b75 b2
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b76 : v 76 := u14x0 (d13161 v h) b95 (neg2 b91) b41 b6 b153 (neg2 b58) b384 b59 b57 b61 (neg2 b11) b75 b2
  have b18 : v 18 := u5x0 h.g12.c1401 (neg2 b73) b22 b71 (neg2 b76)
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b63 : v 63 := u9x0 (d13163 v h) (neg2 b62) b95 b156 (neg2 b58) b328 b57 b61 b2
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c194 (neg2 b11) (neg2 b62) (neg2 b63)
  have b74 : ¬ v 74 := u7x1 (d13162 v h) (neg2 b63) (neg2 b62) (neg2 b18) (neg2 b76) (neg2 b58) (neg2 b11)
  have b20 : v 20 := u5x0 h.g13.c1488 (neg2 b73) b22 b23 (neg2 b76)
  have b96 : ¬ v 96 := u5x4 h.g21.c2954 b59 b61 b74 b75
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b15 : ¬ v 15 := u4x1 h.g2.c195 (neg2 b11) (neg2 b62) (neg2 b64)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b78 : v 78 := u4x0 (d7906 v h) b7 b15 b13
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b240 : v 240 := u6x0 (d10171 v h) (neg2 b11) (neg2 b1) b132 (neg2 b5) b168
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b237 : v 237 := u5x2 h.g32.c4020 (neg2 b240) b236 b238 b239
  exact u3x3 h.g31.c4000 (neg2 b237) (neg2 b78) b28

theorem d13165 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b156 : ¬ v 156 := u7x0 (d13157 v h) b6 b59 b61 (neg2 b11) b75 (neg2 b1)
  have b198 : ¬ v 198 := u12x0 (d13158 v h) b156 b19 b41 b6 (neg2 b58) b59 b57 b61 (neg2 b11) b75 b2
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : ¬ v 95 := u3x1 h.g29.c3746 (neg2 b197) b59
  have b76 : v 76 := u14x0 (d13161 v h) b95 (neg2 b91) b41 b6 b153 (neg2 b58) b384 b59 b57 b61 (neg2 b11) b75 b2
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b62 : ¬ v 62 := u7x0 (d13164 v h) b6 b59 b61 (neg2 b11) b75 (neg2 b1)
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b12 : v 12 := u4x2 (d11657 v h) (neg2 b176) b22 b6
  have b174 : v 174 := u4x2 h.g27.c3606 (neg2 b176) b173 b175
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  have b54 : v 54 := u3x2 h.g27.c3596 (neg2 b174) (neg2 b91)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d13166 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 6 ∨ v 328 ∨ v 59 ∨ v 326 ∨ ¬ v 11 ∨ v 107 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d13167 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 86 ∨ v 3 ∨ v 12 ∨ ¬ v 5 ∨ v 176 ∨ v 138 ∨ v 197 ∨ v 247 ∨ ¬ v 76 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b43 : v 43 := u3x2 h.g28.c3737 (neg2 b196) (neg2 b86)
  have b18 : v 18 := u5x0 h.g12.c1401 (neg2 b73) b22 b71 (neg2 b76)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d13168 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 176 ∨ ¬ v 180 ∨ ¬ v 68 ∨ v 138 ∨ v 197 ∨ v 247 ∨ ¬ v 64 ∨ v 62 ∨ ¬ v 76 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  have b86 : v 86 := u2x1 h.g27.c3615 (neg2 b178)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  have b73 : ¬ v 73 := u13x0 (d13167 v h) (neg2 b86) b3 b12 (neg2 b5) b176 b138 b197 b247 (neg2 b76) b57 (neg2 b11) (neg2 b1)
  have b43 : v 43 := u5x0 h.g18.c2260 b73 (neg2 b86) b75 b48
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d13169 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 76 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b6 : v 6 := u6x0 (d13165 v h) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u8x0 (d13166 v h) (neg2 b6) b328 b59 b326 (neg2 b11) b107 b261
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b176 : ¬ v 176 := u3x1 h.g53.c7214 (neg2 b355) b62
  have b5 : ¬ v 5 := u16x0 (d13168 v h) b176 (neg2 b180) (neg2 b68) b138 b197 b247 (neg2 b64) b62 (neg2 b76) (neg2 b6) (neg2 b58) b57 (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u4x1 (d7872 v h) b75 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u4x4 (d13129 v h) (neg2 b196) (neg2 b106) (neg2 b74) b101

theorem d13170 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 68 ∨ v 197 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b74 : v 74 := u4x1 (d7872 v h) b75 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u4x4 (d13129 v h) (neg2 b196) (neg2 b106) (neg2 b74) b101

theorem d13171 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 86 ∨ v 348 ∨ v 215 ∨ v 213 ∨ ¬ v 14 ∨ v 350 ∨ ¬ v 68 ∨ ¬ v 6 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b214 : ¬ v 214 := u3x0 h.g30.c3853 (neg2 b86) b47
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u2x2 h.g52.c7158 (neg2 b349) b216

theorem d13172 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 76 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u7x0 (d13169 v h) (neg2 b76) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b6 : v 6 := u6x0 (d13165 v h) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u8x0 (d13166 v h) (neg2 b6) b328 b59 b326 (neg2 b11) b107 b261
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b5 : v 5 := u5x0 (d13170 v h) (neg2 b68) b197 b75 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  have b86 : v 86 := u2x1 h.g27.c3615 (neg2 b178)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b46 : ¬ v 46 := u4x1 h.g8.c739 (neg2 b42) (neg2 b58) (neg2 b62)
  have b106 : ¬ v 106 := u10x0 (d13171 v h) (neg2 b86) b348 b215 b213 (neg2 b14) b350 (neg2 b68) (neg2 b6) b2
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b138 : v 138 := u13x6 (d13167 v h) (neg2 b73) (neg2 b86) b3 b12 (neg2 b5) b176 b197 b247 (neg2 b76) b57 (neg2 b11) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b87 : ¬ v 87 := u3x1 h.g24.c3363 (neg2 b138) b46
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b43 : v 43 := u3x2 h.g28.c3737 (neg2 b196) (neg2 b86)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d13173 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b62 : v 62 := u7x0 (d13169 v h) (neg2 b76) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b96 : v 96 := u7x0 (d13172 v h) (neg2 b76) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b74 : v 74 := u5x2 h.g21.c2954 b59 b61 b75 (neg2 b96)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  exact u7x7 (d13162 v h) (neg2 b63) (neg2 b74) (neg2 b62) (neg2 b18) (neg2 b76) (neg2 b58) (neg2 b11)

theorem d13174 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 23 ∨ v 13 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  exact u6x6 (d11585 v h) (neg2 b74) b13 b215 b179 b251 b23

theorem d13175 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 13 ∨ ¬ v 184 ∨ ¬ v 63 ∨ ¬ v 67 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 153 ∨ ¬ v 58 ∨ v 57 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b182 : v 182 := u4x2 h.g28.c3656 (neg2 b184) b181 b183
  have b86 : v 86 := u2x1 h.g27.c3640 (neg2 b182)
  have b41 : v 41 := u11x6 (d13160 v h) (neg2 b182) (neg2 b16) b13 (neg2 b63) (neg2 b74) (neg2 b17) b153 (neg2 b58) b57 b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13176 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 308 ∨ v 46 ∨ v 230 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d13177 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 196 ∨ ¬ v 67 ∨ v 198 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13178 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 62 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b94 : ¬ v 94 := u8x0 (d13166 v h) (neg2 b6) b328 b59 b326 (neg2 b11) b107 b261
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b383 : v 383 := u4x2 h.g56.c7456 (neg2 b96) b382 b384
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b95 : ¬ v 95 := u5x3 h.g20.c2795 b57 b61 b66 (neg2 b96)
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b184 : v 184 := u2x1 h.g56.c7440 (neg2 b383)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b13 : ¬ v 13 := u4x1 h.g2.c194 (neg2 b11) (neg2 b62) (neg2 b63)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b378 : ¬ v 378 := u2x0 h.g55.c7398 b256
  have b105 : ¬ v 105 := u11x0 (d13175 v h) b13 (neg2 b184) (neg2 b63) (neg2 b67) (neg2 b74) (neg2 b6) b153 (neg2 b58) b57 b2
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b5 : v 5 := u5x0 (d13177 v h) b196 (neg2 b67) b198 (neg2 b199)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b182 : v 182 := u4x2 h.g28.c3656 (neg2 b184) b181 b183
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b86 : v 86 := u2x1 h.g27.c3640 (neg2 b182)
  have b24 : v 24 := u3x2 h.g27.c3643 (neg2 b182) (neg2 b74)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b48 : ¬ v 48 := u4x3 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b42)
  have b218 : v 218 := u4x2 h.g30.c3888 (neg2 b220) b217 b219
  exact u3x3 h.g30.c3878 (neg2 b218) (neg2 b86) b48

theorem d13179 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b6 : v 6 := u6x0 (d13165 v h) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u8x0 (d13166 v h) (neg2 b6) b328 b59 b326 (neg2 b11) b107 b261
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b76 : ¬ v 76 := u6x0 (d13173 v h) b59 b61 (neg2 b11) b75 (neg2 b1)
  have b74 : v 74 := u5x2 h.g21.c2953 b59 b61 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2971 b59 b61 b75 b76
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b96 : ¬ v 96 := u10x0 (d13178 v h) (neg2 b62) (neg2 b74) (neg2 b6) b59 b57 b61 (neg2 b11) b107 (neg2 b1)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b5 : v 5 := u5x0 (d13170 v h) (neg2 b68) b197 b75 (neg2 b1)
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b23 : v 23 := u4x1 (d13174 v h) (neg2 b68) b13 (neg2 b74)
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b18) (neg2 b23)
  have b86 : v 86 := u2x1 h.g27.c3615 (neg2 b178)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b214 : ¬ v 214 := u3x0 h.g30.c3853 (neg2 b86) b47
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u2x2 h.g52.c7158 (neg2 b349) b216

theorem d13180 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 86 ∨ v 13 ∨ v 251 ∨ ¬ v 74 ∨ v 249 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b23 : v 23 := u4x1 (d13174 v h) (neg2 b68) b13 (neg2 b74)
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  have b250 : ¬ v 250 := u3x0 h.g32.c4085 (neg2 b86) b47
  have b214 : ¬ v 214 := u3x0 h.g30.c3853 (neg2 b86) b47
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b180 : v 180 := u6x2 (d8401 v h) (neg2 b68) b214 b250 b13 b249
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b18) (neg2 b23)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13181 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 144 ∨ v 96 ∨ v 306 ∨ v 305 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b95 : ¬ v 95 := u5x3 h.g20.c2812 b57 b61 b62 b68
  have b63 : v 63 := u5x3 h.g20.c2815 b57 b61 b62 b68
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  exact u3x3 h.g48.c6816 (neg2 b307) (neg2 b216) b14

theorem d13182 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 96 ∨ ¬ v 74 ∨ v 327 ∨ v 306 ∨ v 62 ∨ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b68 : v 68 := u11x0 (d13181 v h) b144 b96 b306 b305 b62 (neg2 b6) (neg2 b59) b57 b61 b2
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b23 : v 23 := u4x1 (d13174 v h) (neg2 b68) b13 (neg2 b74)
  have b86 : ¬ v 86 := u7x1 (d13180 v h) (neg2 b68) b13 b251 (neg2 b74) b249 b2
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b58)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b39 : v 39 := u5x1 h.g42.c5804 b13 b153 b189 b63
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b34 : ¬ v 34 := u4x2 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b39)
  have b21 : ¬ v 21 := u4x0 h.g5.c416 (neg2 b23) (neg2 b37) (neg2 b39)
  have b33 : v 33 := u10x6 (d12585 v h) b34 (neg2 b68) b3 b4 b155 b2 (neg2 b6) b114 (neg2 b5)
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  exact u4x4 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d13184 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 87 ∨ v 14 ∨ v 63 ∨ ¬ v 13 ∨ v 247 ∨ v 306 ∨ v 3 ∨ v 245 ∨ ¬ v 11 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6816 (neg2 b216) b14
  have b47 : v 47 := u5x2 h.g43.c5852 b14 b122 (neg2 b216) b63
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b246 : ¬ v 246 := u3x0 h.g32.c4060 (neg2 b87) b46
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d13185 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 13 ∨ v 96 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 354 ∨ v 93 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b216 : ¬ v 216 := u11x0 (d13184 v h) (neg2 b87) b14 b63 (neg2 b13) b247 b306 b3 b245 (neg2 b11) b122
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b348 : v 348 := u4x1 h.g53.c7174 (neg2 b87) b349 b350
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b41 : v 41 := u2x1 (d8078 v h) (neg2 b348)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : v 308 := u7x1 (d13176 v h) (neg2 b5) b46 b230 (neg2 b6) (neg2 b11) (neg2 b1)
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d13186 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 74 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b13 : v 13 := u13x0 (d13182 v h) b96 (neg2 b74) b327 b306 b62 b3 (neg2 b5) (neg2 b6) (neg2 b59) b57 b61 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2817 b57 b61 b62 b63
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b10 : v 10 := u5x1 h.g10.c1092 b3 b66 b14 b16
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b156 : ¬ v 156 := u10x0 (d13185 v h) (neg2 b13) b96 (neg2 b5) (neg2 b6) (neg2 b59) b354 b93 (neg2 b11) (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d13187 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b189 : ¬ v 189 := u6x1 (d10631 v h) (neg2 b59) (neg2 b4) (neg2 b6) (neg2 b5) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d13188 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 39 ∨ v 180 ∨ v 13 ∨ v 14 ∨ v 306 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b225 : v 225 := u5x4 h.g42.c5802 b13 b39 b153 b189
  have b252 : ¬ v 252 := u5x4 h.g42.c5803 b13 b39 b153 b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  exact u3x3 h.g48.c6816 (neg2 b307) (neg2 b216) b14

theorem d13189 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 88 ∨ v 246 ∨ v 306 ∨ v 3 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d13190 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b95 : ¬ v 95 := u5x3 h.g20.c2795 b57 b61 b66 (neg2 b96)
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b4 : ¬ v 4 := u7x0 (d13187 v h) (neg2 b10) (neg2 b5) (neg2 b6) (neg2 b59) b61 (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b58 : v 58 := u3x2 h.g26.c3489 (neg2 b157) (neg2 b96)
  have b189 : ¬ v 189 := u8x0 (d13189 v h) (neg2 b88) b246 b306 b3 b57 (neg2 b11) (neg2 b1)
  have b39 : v 39 := u8x1 (d13188 v h) b189 b180 b13 b14 b306 b3 (neg2 b70)
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b194 : v 194 := u7x3 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b230 (neg2 b5) (neg2 b1)
  exact u5x5 (d9995 v h) b4 (neg2 b194) b305 b308 b2

theorem d13191 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 14 ∨ v 96 ∨ v 306 ∨ v 305 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  exact u11x11 (d13181 v h) b68 b144 b96 b306 b305 b62 (neg2 b6) (neg2 b59) b57 b61 b2

theorem d13192 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b96 : ¬ v 96 := u8x0 (d13190 v h) (neg2 b5) (neg2 b6) (neg2 b59) b57 b61 (neg2 b11) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b13 : v 13 := u11x0 (d13191 v h) b14 b96 b306 b305 b62 (neg2 b6) (neg2 b59) b57 b61 b2
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b156 : ¬ v 156 := u10x0 (d13185 v h) (neg2 b13) b96 (neg2 b5) (neg2 b6) (neg2 b59) b354 b93 (neg2 b11) (neg2 b1)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b177 : ¬ v 177 := u3x0 h.g27.c3610 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d13193 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 64 ∨ ¬ v 14 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u5x5 h.g17.c2149 b41 b45 b66 b47 b48

theorem d13194 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b96 : ¬ v 96 := u8x0 (d13190 v h) (neg2 b5) (neg2 b6) (neg2 b59) b57 b61 (neg2 b11) (neg2 b1)
  have b74 : ¬ v 74 := u9x1 (d13186 v h) b96 (neg2 b5) (neg2 b6) (neg2 b59) b57 b61 (neg2 b11) (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b14 : v 14 := u9x0 (d13192 v h) (neg2 b73) (neg2 b5) (neg2 b6) (neg2 b59) b57 b61 (neg2 b11) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2817 b57 b61 b62 b63
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b4 : ¬ v 4 := u7x0 (d13187 v h) (neg2 b10) (neg2 b5) (neg2 b6) (neg2 b59) b61 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u7x0 (d13193 v h) (neg2 b64) (neg2 b14) (neg2 b5) (neg2 b6) (neg2 b59) (neg2 b1)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  have b252 : v 252 := u2x1 h.g52.c7166 (neg2 b350)
  have b360 : ¬ v 360 := u3x0 h.g53.c7256 (neg2 b252) b13
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : ¬ v 208 := u3x1 h.g53.c7246 (neg2 b359) b9
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d13195 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 5 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b51 : ¬ v 51 := u4x1 h.g9.c764 (neg2 b50) (neg2 b58) (neg2 b59)
  have b56 : ¬ v 56 := u4x1 h.g9.c769 (neg2 b50) (neg2 b58) (neg2 b64)
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b235 : v 235 := u5x4 h.g44.c6259 b24 b127 b48 b56
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d13196 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 48 ∨ v 218 ∨ v 254 ∨ v 184 ∨ ¬ v 64 ∨ v 180 ∨ v 250 ∨ v 214 ∨ ¬ v 63 ∨ v 155 ∨ v 93 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b13 : v 13 := u6x4 (d8401 v h) (neg2 b68) b214 b180 b250 b249
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b15 : ¬ v 15 := u4x1 h.g2.c196 (neg2 b13) (neg2 b63) (neg2 b64)
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d13197 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 182 ∨ v 218 ∨ v 254 ∨ v 184 ∨ ¬ v 64 ∨ v 180 ∨ v 250 ∨ v 214 ∨ ¬ v 63 ∨ v 155 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  have b68 : ¬ v 68 := u13x0 (d13196 v h) b48 b218 b254 b184 (neg2 b64) b180 b250 b214 (neg2 b63) b155 b93 b2
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b13 : ¬ v 13 := u4x0 h.g2.c196 (neg2 b15) (neg2 b63) (neg2 b64)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d13198 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 160 ∨ v 43 ∨ v 155 ∨ v 196 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d13199 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ v 57 ∨ v 61 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b67 : ¬ v 67 := u7x0 (d13198 v h) b160 b43 b155 b196 b5 (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d13200 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 43 ∨ ¬ v 63 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  exact u15x15 (d13197 v h) (neg2 b43) b182 b218 b254 b184 (neg2 b64) b180 b250 b214 (neg2 b63) b155 (neg2 b59) b57 b61 b2

theorem d13201 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 144 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b49 : v 49 := u2x1 (d8086 v h) (neg2 b379)
  have b55 : v 55 := u3x2 h.g55.c7414 (neg2 b379) (neg2 b144)
  exact u4x4 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49) (neg2 b55)

theorem d13202 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ v 379 ∨ v 39 ∨ v 38 ∨ ¬ v 81 ∨ v 376 ∨ ¬ v 157 ∨ ¬ v 198 ∨ v 95 ∨ v 64 ∨ ¬ v 18 ∨ v 127 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 326 ∨ v 93 ∨ v 75 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b378 : ¬ v 378 := u2x0 h.g55.c7398 b256
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b328 : ¬ v 328 := u3x0 h.g50.c6991 (neg2 b220) b64
  have b380 : v 380 := u4x2 h.g55.c7431 (neg2 b92) b379 b381
  have b184 : v 184 := u2x1 h.g55.c7415 (neg2 b380)
  have b16 : v 16 := u3x1 (d12731 v h) (neg2 b184) b261
  have b327 : ¬ v 327 := u3x0 h.g50.c6983 (neg2 b184) b64
  have b24 : v 24 := u5x0 h.g44.c6249 b127 (neg2 b184) (neg2 b220) b64
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b4 : ¬ v 4 := u4x0 h.g2.c209 (neg2 b16) (neg2 b18) (neg2 b24)
  have b19 : ¬ v 19 := u4x2 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b24)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b58 : v 58 := u3x2 h.g26.c3489 (neg2 b157) (neg2 b96)
  have b34 : v 34 := u5x0 h.g16.c1894 (neg2 b81) b38 b39 b72
  have b35 : v 35 := u5x0 h.g16.c1969 (neg2 b81) b38 b75 b76
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d13203 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u8x0 (d13194 v h) (neg2 b6) (neg2 b59) b57 b61 (neg2 b11) b107 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b63 : v 63 := u7x0 (d13195 v h) b5 (neg2 b59) b57 b61 b75 (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b43 : v 43 := u6x0 (d13199 v h) b5 b57 b61 b75 (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  have b64 : ¬ v 64 := u9x0 (d13200 v h) (neg2 b43) (neg2 b63) b155 (neg2 b6) (neg2 b59) b57 b61 b2
  have b67 : v 67 := u5x3 h.g20.c2793 b57 b61 b66 b64
  have b95 : ¬ v 95 := u5x3 h.g20.c2796 b57 b61 b66 b64
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b143 : ¬ v 143 := u3x0 h.g25.c3396 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b329 : v 329 := u5x1 h.g51.c7025 (neg2 b67) b330 b331 b332
  have b144 : v 144 := u2x1 h.g50.c6993 (neg2 b329)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b376 : ¬ v 376 := u3x0 h.g55.c7389 (neg2 b144) b47
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b379 : ¬ v 379 := u3x0 (d13201 v h) (neg2 b144) (neg2 b1)
  have b256 : v 256 := u18x0 (d13202 v h) b379 b39 b38 (neg2 b81) b376 (neg2 b157) (neg2 b198) b95 b64 (neg2 b18) b127 (neg2 b6) (neg2 b59) b326 b93 b75 b261
  have b254 : v 254 := u4x2 h.g33.c4120 (neg2 b256) b253 b255
  have b94 : v 94 := u2x1 h.g33.c4104 (neg2 b254)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b51 : ¬ v 51 := u4x1 h.g9.c764 (neg2 b50) (neg2 b58) (neg2 b59)
  have b55 : ¬ v 55 := u4x1 h.g9.c768 (neg2 b50) (neg2 b58) (neg2 b63)
  have b235 : ¬ v 235 := u6x0 (d12725 v h) b51 (neg2 b67) b5 (neg2 b199) b196
  exact u5x5 h.g43.c5961 b23 (neg2 b144) b47 b55 b235

theorem d13206 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 127 ∨ ¬ v 197 ∨ v 247 ∨ ¬ v 13 ∨ v 19 ∨ v 307 ∨ v 6 ∨ v 245 ∨ ¬ v 11 ∨ v 75 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b54 : ¬ v 54 := u4x2 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b55)
  have b51 : ¬ v 51 := u4x2 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b55)
  have b246 : ¬ v 246 := u3x0 h.g32.c4061 (neg2 b91) b54
  have b125 : ¬ v 125 := u3x0 h.g24.c3281 (neg2 b91) b51
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  have b76 : ¬ v 76 := u3x1 h.g24.c3286 (neg2 b126) b19
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b53 : v 53 := u5x1 h.g20.c2646 b51 b54 b75 b76
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  exact u4x4 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50) (neg2 b53)

theorem d13207 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 197 ∨ ¬ v 13 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b55 : ¬ v 55 := u12x0 (d13206 v h) (neg2 b127) (neg2 b197) b247 (neg2 b13) b19 b307 b6 b245 (neg2 b11) b75 b2
  have b39 : v 39 := u5x1 h.g43.c5972 b23 b163 b55 b63
  have b35 : ¬ v 35 := u4x2 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b39)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b54 : v 54 := u5x3 h.g42.c5647 b22 b38 b163 b62
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b34 : v 34 := u5x0 h.g15.c1862 b69 b38 b71 (neg2 b84)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b18 : v 18 := u5x0 h.g12.c1406 (neg2 b73) b22 b23 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b40 : ¬ v 40 := u4x1 h.g8.c685 (neg2 b34) (neg2 b58) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b56 : v 56 := u5x3 h.g44.c6295 b24 b40 b163 b235
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  exact u4x4 h.g9.c769 (neg2 b50) (neg2 b56) (neg2 b58) (neg2 b64)

theorem d13208 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 23 ∨ v 63 ∨ ¬ v 13 ∨ v 22 ∨ v 62 ∨ v 163 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b55 : v 55 := u5x3 h.g43.c5918 b23 b127 b163 b63
  exact u4x4 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54) (neg2 b55)

theorem d13209 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b127 : v 127 := u8x0 (d13208 v h) b23 b63 (neg2 b13) b22 b62 b163 (neg2 b11)
  have b197 : ¬ v 197 := u7x1 (d13207 v h) (neg2 b127) (neg2 b13) b61 (neg2 b11) b75 (neg2 b1)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b18 : v 18 := u5x0 h.g12.c1406 (neg2 b73) b22 b23 b72
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b80 : v 80 := u5x4 h.g21.c3058 b60 b61 b62 b63
  have b27 : v 27 := u3x2 h.g29.c3751 (neg2 b198) (neg2 b80)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d13210 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 23 ∨ v 15 ∨ ¬ v 64 ∨ v 63 ∨ v 13 ∨ v 22 ∨ v 62 ∨ v 69 ∨ ¬ v 73 ∨ v 6 ∨ ¬ v 59 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b18 : v 18 := u5x0 h.g12.c1406 (neg2 b73) b22 b23 b72
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b78 : v 78 := u4x0 (d7906 v h) b7 b15 b13
  have b80 : v 80 := u5x4 h.g21.c3058 b60 b61 b62 b63
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b27 : v 27 := u3x2 h.g29.c3751 (neg2 b198) (neg2 b80)
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d13211 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ v 23 ∨ ¬ v 127 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 63 ∨ v 348 ∨ v 22 ∨ v 62 ∨ ¬ v 105 ∨ v 6 ∨ ¬ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b18 : v 18 := u5x0 h.g12.c1406 (neg2 b73) b22 b23 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b44 : ¬ v 44 := u4x3 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u3x1 h.g53.c7245 (neg2 b359) b7
  have b240 : ¬ v 240 := u8x4 (d8994 v h) (neg2 b199) b376 b320 b348 b44 b43 b292
  exact u7x7 (d10088 v h) b204 (neg2 b59) (neg2 b58) b43 b240 b132 (neg2 b158)

theorem d13212 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 127 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 63 ∨ v 13 ∨ ¬ v 105 ∨ v 6 ∨ ¬ v 59 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u14x0 (d13210 v h) b23 b15 (neg2 b64) b63 b13 b22 b62 b69 (neg2 b73) b6 (neg2 b59) b61 (neg2 b1)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b72 : v 72 := u14x0 (d13211 v h) b71 b23 (neg2 b127) (neg2 b64) (neg2 b68) b63 b348 b22 b62 (neg2 b105) b6 (neg2 b59) (neg2 b1)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b51 : v 51 := u3x2 h.g24.c3281 (neg2 b125) (neg2 b91)
  have b35 : v 35 := u3x2 h.g28.c3744 (neg2 b197) (neg2 b83)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g42.c5647 b22 b38 b163 b54 b62

theorem d13213 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 197 ∨ v 22 ∨ v 62 ∨ ¬ v 5 ∨ v 163 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b51 : v 51 := u3x2 h.g24.c3281 (neg2 b125) (neg2 b91)
  have b35 : v 35 := u3x2 h.g28.c3744 (neg2 b197) (neg2 b83)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g42.c5647 b22 b38 b163 b54 b62

theorem d13214 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 127 ∨ v 63 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b23 : v 23 := u12x0 (d13212 v h) (neg2 b127) (neg2 b64) (neg2 b68) b63 b13 (neg2 b105) b6 (neg2 b59) b61 (neg2 b11) (neg2 b1)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b125 : ¬ v 125 := u7x0 (d13213 v h) (neg2 b197) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  have b76 : ¬ v 76 := u3x1 h.g24.c3286 (neg2 b126) b19
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b88 : ¬ v 88 := u3x1 h.g24.c3288 (neg2 b126) b43
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  have b41 : ¬ v 41 := u4x2 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b45 : v 45 := u5x1 h.g17.c2158 b41 (neg2 b86) b47 b48
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d13215 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 198 ∨ v 22 ∨ v 62 ∨ ¬ v 5 ∨ v 163 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b51 : v 51 := u3x2 h.g24.c3289 (neg2 b126) (neg2 b92)
  have b35 : v 35 := u3x2 h.g29.c3752 (neg2 b198) (neg2 b84)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g42.c5647 b22 b38 b163 b54 b62

theorem d13216 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 63 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b23 : v 23 := u12x0 (d13212 v h) (neg2 b127) (neg2 b64) (neg2 b68) b63 b13 (neg2 b105) b6 (neg2 b59) b61 (neg2 b11) (neg2 b1)
  have b197 : ¬ v 197 := u7x0 (d13214 v h) (neg2 b127) b63 b61 (neg2 b11) b75 (neg2 b1)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b126 : ¬ v 126 := u7x0 (d13215 v h) (neg2 b198) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  have b41 : ¬ v 41 := u4x2 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b45 : v 45 := u5x1 h.g17.c2158 b41 (neg2 b86) b47 b48
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d13217 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 58 ∨ v 72 ∨ ¬ v 267 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 22 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d13218 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 235 ∨ ¬ v 71 ∨ ¬ v 58 ∨ v 49 ∨ v 127 ∨ v 357 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 17 ∨ ¬ v 5 ∨ v 6 ∨ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b50 : ¬ v 50 := u4x0 h.g9.c769 (neg2 b56) (neg2 b58) (neg2 b64)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b252 : ¬ v 252 := u3x1 h.g53.c7256 (neg2 b360) b13
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b3 : v 3 := u5x0 h.g33.c4202 b33 b41 b49 b57
  have b4 : v 4 := u3x2 h.g51.c7036 (neg2 b334) (neg2 b158)
  exact u4x4 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d13219 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 49 ∨ v 51 ∨ v 127 ∨ v 234 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 63 ∨ v 13 ∨ v 22 ∨ v 62 ∨ v 6 ∨ ¬ v 59 ∨ v 57 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b71 : v 71 := u13x0 (d13217 v h) (neg2 b58) b72 (neg2 b267) (neg2 b64) (neg2 b68) b22 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) (neg2 b1)
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b18 : ¬ v 18 := u15x0 (d13218 v h) b235 (neg2 b71) (neg2 b58) b49 b127 b357 (neg2 b64) (neg2 b68) b13 (neg2 b17) (neg2 b5) b6 b57 (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b53 : v 53 := u5x1 h.g19.c2628 b51 b74 b75 b76
  have b4 : ¬ v 4 := u4x0 h.g3.c318 (neg2 b10) (neg2 b50) (neg2 b53)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13220 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ ¬ v 267 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 63 ∨ v 22 ∨ v 62 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  exact u13x13 (d13217 v h) b71 (neg2 b58) b72 (neg2 b267) (neg2 b64) (neg2 b68) b22 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) (neg2 b1)

theorem d13221 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 58 ∨ v 235 ∨ ¬ v 91 ∨ v 127 ∨ v 357 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 13 ∨ v 163 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b359 : ¬ v 359 := u2x0 h.g53.c7241 b220
  have b50 : ¬ v 50 := u4x0 h.g9.c769 (neg2 b56) (neg2 b58) (neg2 b64)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b252 : ¬ v 252 := u3x1 h.g53.c7256 (neg2 b360) b13
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  exact u2x2 h.g53.c7191 (neg2 b353) b252

theorem d13222 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 10 ∨ ¬ v 72 ∨ v 235 ∨ v 71 ∨ ¬ v 197 ∨ v 127 ∨ v 22 ∨ v 62 ∨ v 69 ∨ ¬ v 5 ∨ v 163 ∨ ¬ v 11 ∨ v 75 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b53 : v 53 := u5x1 h.g19.c2628 b51 b74 b75 b76
  have b4 : ¬ v 4 := u4x0 h.g3.c318 (neg2 b10) (neg2 b50) (neg2 b53)
  have b12 : ¬ v 12 := u4x1 h.g4.c331 (neg2 b10) (neg2 b53) (neg2 b54)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  exact u3x3 h.g28.c3745 (neg2 b197) (neg2 b87) b43

theorem d13223 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 91 ∨ v 127 ∨ v 357 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 13 ∨ v 163 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b24 : v 24 := u11x0 (d13221 v h) (neg2 b58) b235 (neg2 b91) b127 b357 (neg2 b64) (neg2 b68) b13 b163 b2
  exact u4x4 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58) (neg2 b64)

theorem d13224 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b64 : v 64 := u5x4 h.g20.c2799 b57 b61 b66 b63
  have b96 : ¬ v 96 := u5x4 h.g20.c2798 b57 b61 b66 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b127 : ¬ v 127 := u6x0 (d13216 v h) b63 b61 (neg2 b11) b75 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b198 : ¬ v 198 := u16x0 (d13219 v h) b49 b51 b127 b234 (neg2 b64) (neg2 b68) b63 b13 b22 b62 b6 (neg2 b59) b57 b75 (neg2 b1)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b72 : v 72 := u14x0 (d13220 v h) b71 (neg2 b267) (neg2 b64) (neg2 b68) b63 b22 b62 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) (neg2 b1)
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b18 : v 18 := u15x0 (d13222 v h) (neg2 b10) (neg2 b72) b235 b71 (neg2 b197) b127 b22 b62 b69 (neg2 b5) b163 (neg2 b11) b75 b2
  have b58 : ¬ v 58 := u11x0 (d13223 v h) (neg2 b18) b235 (neg2 b91) b127 b357 (neg2 b64) (neg2 b68) b13 b163 b2
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u5x2 h.g33.c4148 b3 b122 b49 b57
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13225 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 353 ∨ v 58 ∨ v 179 ∨ v 215 ∨ v 351 ∨ v 213 ∨ v 177 ∨ v 62 ∨ v 6 ∨ v 354 ∨ v 93 ∨ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b96 : ¬ v 96 := u5x4 h.g21.c2891 b58 b61 b62 b71
  have b72 : v 72 := u5x4 h.g21.c2890 b58 b61 b62 b71
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b50 : v 50 := u3x2 h.g53.c7185 (neg2 b352) (neg2 b158)
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b90 : ¬ v 90 := u3x1 h.g27.c3621 (neg2 b178) b55
  have b214 : v 214 := u4x2 h.g30.c3863 (neg2 b216) b213 b215
  exact u2x2 h.g30.c3847 (neg2 b214) b90

theorem d13226 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 179 ∨ v 215 ∨ v 251 ∨ v 217 ∨ v 148 ∨ ¬ v 64 ∨ ¬ v 63 ∨ v 351 ∨ v 333 ∨ v 213 ∨ v 177 ∨ v 195 ∨ v 62 ∨ v 6 ∨ v 354 ∨ v 93 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b197 : ¬ v 197 := u14x0 (d13225 v h) b353 b58 b179 b215 b351 b213 b177 b62 b6 b354 b93 b61 b2
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b71 : v 71 := u5x3 h.g21.c2890 b58 b61 b62 b72
  have b16 : v 16 := u7x0 (d13093 v h) b254 b253 b217 b148 (neg2 b71) b2
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b14 : ¬ v 14 := u4x0 h.g4.c364 (neg2 b16) (neg2 b63) (neg2 b64)
  have b180 : v 180 := u2x1 h.g51.c7034 (neg2 b334)
  exact u3x3 (d12719 v h) (neg2 b180) b14 b261

theorem d13227 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 198 ∨ ¬ v 58 ∨ ¬ v 68 ∨ v 357 ∨ ¬ v 64 ∨ ¬ v 63 ∨ v 13 ∨ v 62 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b126 : ¬ v 126 := u7x0 (d13215 v h) (neg2 b198) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b18 : ¬ v 18 := u15x0 (d13218 v h) b235 (neg2 b71) (neg2 b58) b49 b127 b357 (neg2 b64) (neg2 b68) b13 (neg2 b17) (neg2 b5) b6 b57 (neg2 b1)
  have b23 : v 23 := u5x3 h.g12.c1406 b18 (neg2 b73) b22 b72
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b24 : ¬ v 24 := u4x1 h.g6.c504 (neg2 b23) (neg2 b63) (neg2 b64)
  have b56 : ¬ v 56 := u4x1 h.g9.c769 (neg2 b50) (neg2 b58) (neg2 b64)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d13228 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 58 ∨ ¬ v 68 ∨ ¬ v 64 ∨ ¬ v 63 ∨ v 13 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 59 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b71 : ¬ v 71 := u15x0 (d13227 v h) (neg2 b198) (neg2 b58) (neg2 b68) b357 (neg2 b64) (neg2 b63) b13 b62 (neg2 b73) (neg2 b5) b6 b57 (neg2 b11) (neg2 b1)
  have b267 : ¬ v 267 := u13x3 (d13217 v h) b71 (neg2 b58) b72 (neg2 b64) (neg2 b68) b22 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) (neg2 b1)
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b273 : ¬ v 273 := u2x0 (d12929 v h) (neg2 b265)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  exact u2x2 h.g53.c7241 (neg2 b359) b220

theorem d13229 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 68 ∨ ¬ v 64 ∨ v 22 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b267 : ¬ v 267 := u13x3 (d13217 v h) b71 (neg2 b58) b72 (neg2 b64) (neg2 b68) b22 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) (neg2 b1)
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b273 : ¬ v 273 := u2x0 (d12929 v h) (neg2 b265)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  exact u2x2 h.g53.c7241 (neg2 b359) b220

theorem d13230 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 64 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b63 : v 63 := u5x0 (d13224 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b58 : v 58 := u19x0 (d13226 v h) b179 b215 b251 b217 b148 (neg2 b64) (neg2 b63) b351 b333 b213 b177 b195 b62 b6 b354 b93 b61 (neg2 b1)
  have b198 : ¬ v 198 := u14x0 (d13228 v h) (neg2 b58) (neg2 b68) (neg2 b64) (neg2 b63) b13 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) b57 (neg2 b11) (neg2 b1)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b125 : ¬ v 125 := u7x0 (d13213 v h) (neg2 b197) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b72 : v 72 := u12x0 (d13229 v h) b71 (neg2 b58) (neg2 b68) (neg2 b64) b22 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) (neg2 b1)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b18 : v 18 := u15x0 (d13222 v h) (neg2 b10) (neg2 b72) b235 b71 (neg2 b197) b127 b22 b62 b69 (neg2 b5) b163 (neg2 b11) b75 b2
  exact u11x11 (d13223 v h) (neg2 b58) (neg2 b18) b235 (neg2 b91) b127 b357 (neg2 b64) (neg2 b68) b13 b163 b2

theorem d13231 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 58 ∨ v 156 ∨ ¬ v 63 ∨ v 213 ∨ v 177 ∨ v 141 ∨ v 249 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13232 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 58 ∨ ¬ v 67 ∨ ¬ v 64 ∨ ¬ v 63 ∨ v 13 ∨ v 22 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 59 ∨ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b72 : ¬ v 72 := u9x0 (d13231 v h) (neg2 b58) b156 (neg2 b63) b213 b177 b141 b249 b2
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b78 : v 78 := u4x0 (d7906 v h) b7 b15 b13
  have b204 : ¬ v 204 := u3x1 h.g51.c7013 (neg2 b331) b7
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b27 : ¬ v 27 := u4x1 h.g7.c596 (neg2 b26) (neg2 b58) (neg2 b59)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b168 : v 168 := u4x0 (d8022 v h) b204 b25 b57
  exact u8x8 (d13063 v h) b25 b28 (neg2 b168) b313 (neg2 b240) b7 b27 (neg2 b199)

theorem d13233 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 235 ∨ v 127 ∨ ¬ v 58 ∨ ¬ v 64 ∨ ¬ v 63 ∨ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b24 : ¬ v 24 := u4x1 h.g5.c489 (neg2 b18) (neg2 b58) (neg2 b64)
  have b55 : v 55 := u5x3 h.g43.c5916 b23 b127 b163 b235
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  exact u4x4 h.g9.c784 (neg2 b55) (neg2 b56) (neg2 b63) (neg2 b64)

theorem d13234 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 233 ∨ ¬ v 67 ∨ ¬ v 64 ∨ ¬ v 63 ∨ v 13 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 59 ∨ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : ¬ v 72 := u9x0 (d13231 v h) (neg2 b58) b156 (neg2 b63) b213 b177 b141 b249 b2
  have b71 : v 71 := u14x0 (d13232 v h) (neg2 b58) (neg2 b67) (neg2 b64) (neg2 b63) b13 b22 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) b57 (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b126 : ¬ v 126 := u7x0 (d13215 v h) (neg2 b198) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b18 : ¬ v 18 := u7x0 (d13233 v h) b235 b127 (neg2 b58) (neg2 b64) (neg2 b63) b163
  have b23 : v 23 := u5x3 h.g12.c1406 b18 (neg2 b73) b22 b72
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b24 : ¬ v 24 := u4x1 h.g6.c504 (neg2 b23) (neg2 b63) (neg2 b64)
  have b56 : ¬ v 56 := u4x1 h.g9.c769 (neg2 b50) (neg2 b58) (neg2 b64)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d13235 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x0 (d13224 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b68 : ¬ v 68 := u6x0 (d13230 v h) (neg2 b64) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2791 b57 b61 b66 b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2794 b57 b61 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b58 : ¬ v 58 := u14x0 (d13234 v h) b233 (neg2 b67) (neg2 b64) (neg2 b63) b13 b69 (neg2 b73) (neg2 b5) b6 (neg2 b59) b57 (neg2 b11) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b71 : v 71 := u5x3 h.g21.c2891 b58 b61 b62 (neg2 b96)
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b16 : v 16 := u7x0 (d13093 v h) b254 b253 b217 b148 (neg2 b71) b2
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b218 : v 218 := u4x2 h.g30.c3888 (neg2 b220) b217 b219
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b48 : v 48 := u3x2 h.g30.c3878 (neg2 b218) (neg2 b86)
  exact u4x4 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42) (neg2 b48)

theorem d13236 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b64 : ¬ v 64 := u5x0 (d13235 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2793 b57 b61 b66 b64
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b95 : ¬ v 95 := u5x3 h.g20.c2796 b57 b61 b66 b64
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b71 : v 71 := u5x3 h.g21.c2892 b58 b61 b62 b64
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b126 : ¬ v 126 := u7x0 (d13215 v h) (neg2 b198) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b43 : v 43 := u5x0 h.g18.c2312 b45 (neg2 b86) b75 b76
  have b9 : v 9 := u5x0 h.g40.c5172 b37 b45 b189 b61
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b3 : ¬ v 3 := u4x2 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b10)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d13237 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 235 ∨ v 49 ∨ v 127 ∨ ¬ v 10 ∨ ¬ v 92 ∨ ¬ v 71 ∨ ¬ v 58 ∨ ¬ v 63 ∨ v 13 ∨ ¬ v 17 ∨ v 335 ∨ v 249 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  have b252 : v 252 := u2x1 h.g51.c7050 (neg2 b336)
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b55 : v 55 := u3x2 h.g33.c4094 (neg2 b251) (neg2 b92)
  have b50 : ¬ v 50 := u4x0 h.g9.c768 (neg2 b55) (neg2 b58) (neg2 b63)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d13238 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u5x0 (d13236 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b64 : ¬ v 64 := u5x0 (d13235 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b95 : ¬ v 95 := u5x3 h.g20.c2796 b57 b61 b66 b64
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b67 : v 67 := u5x3 h.g20.c2793 b57 b61 b66 b64
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b63 : v 63 := u5x0 (d13224 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b126 : ¬ v 126 := u7x0 (d13215 v h) (neg2 b198) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b4 : ¬ v 4 := u14x0 (d13237 v h) b235 b49 b127 (neg2 b10) (neg2 b92) (neg2 b71) (neg2 b58) (neg2 b63) b13 (neg2 b17) b335 b249 b2
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  exact u5x5 h.g17.c2193 b42 b69 b46 b47 (neg2 b88)

theorem d13239 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b59 : v 59 := u5x0 (d13179 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d13203 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b13 : ¬ v 13 := u5x0 (d13209 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b63 : v 63 := u5x0 (d13224 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b64 : ¬ v 64 := u5x0 (d13235 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b67 : v 67 := u5x3 h.g20.c2793 b57 b61 b66 b64
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b58 : v 58 := u5x0 (d13236 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b72 : ¬ v 72 := u9x0 (d13231 v h) (neg2 b58) b156 (neg2 b63) b213 b177 b141 b249 b2
  have b71 : ¬ v 71 := u5x0 (d13238 v h) b61 (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  have b275 : ¬ v 275 := u3x0 h.g46.c6551 (neg2 b216) b13
  have b267 : ¬ v 267 := u3x0 h.g45.c6485 (neg2 b216) b23
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 (d12929 v h) (neg2 b273) (neg2 b265)

theorem d13240 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 21 ∨ v 13 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g37.c4713 b6 b122 b43 (neg2 b199)
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b37 : v 37 := u5x1 h.g40.c5317 b21 b163 (neg2 b208) b235
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  exact u9x9 (d10509 v h) (neg2 b230) b346 b374 b290 b82 b345 b373 b289 b34

theorem d13241 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 13 ∨ ¬ v 63 ∨ v 71 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u9x0 (d13231 v h) (neg2 b58) b156 (neg2 b63) b213 b177 b141 b249 b2
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b43 : v 43 := u8x0 (d13240 v h) b21 b13 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b47 : ¬ v 47 := u4x1 h.g8.c740 (neg2 b42) (neg2 b58) (neg2 b63)
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b68 : v 68 := u5x4 h.g17.c2165 b41 b45 b46 b47
  have b24 : ¬ v 24 := u4x1 h.g5.c433 (neg2 b18) (neg2 b42) (neg2 b48)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b8 : ¬ v 8 := u4x1 h.g2.c205 (neg2 b4) (neg2 b18) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b16 : ¬ v 16 := u4x1 h.g3.c293 (neg2 b4) (neg2 b42) (neg2 b48)
  exact u5x5 h.g12.c1263 b8 b10 (neg2 b70) b14 b16

theorem d13242 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 23 ∨ ¬ v 18 ∨ v 46 ∨ ¬ v 43 ∨ ¬ v 87 ∨ v 13 ∨ v 71 ∨ v 22 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u7x0 (d12175 v h) b71 (neg2 b43) b72 (neg2 b5) b69 (neg2 b58)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b48 : v 48 := u5x4 h.g17.c2146 b41 b45 b66 (neg2 b87)
  have b24 : ¬ v 24 := u4x1 h.g5.c433 (neg2 b18) (neg2 b42) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b78 : v 78 := u4x0 (d7906 v h) b7 b15 b13
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  exact u4x4 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d13243 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 13 ∨ ¬ v 63 ∨ v 6 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13244 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 63 ∨ v 71 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b156 : v 156 := u12x0 (d13241 v h) b13 (neg2 b63) b71 b69 (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b72 : ¬ v 72 := u7x0 (d13243 v h) b13 (neg2 b63) b6 (neg2 b61) b75 (neg2 b70)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b43 : v 43 := u8x0 (d13240 v h) b21 b13 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b46 : v 46 := u15x3 (d13242 v h) b72 b23 (neg2 b18) (neg2 b43) (neg2 b87) b13 b71 b22 b69 (neg2 b73) (neg2 b5) (neg2 b58) (neg2 b61) (neg2 b1)
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d13245 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 18 ∨ v 47 ∨ v 46 ∨ ¬ v 43 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 23 ∨ v 59 ∨ v 71 ∨ v 22 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b24 : ¬ v 24 := u4x1 h.g5.c433 (neg2 b18) (neg2 b42) (neg2 b48)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b26 : ¬ v 26 := u4x0 h.g6.c540 (neg2 b27) (neg2 b42) (neg2 b43)
  exact u7x7 (d12376 v h) b71 b2 b72 b26 (neg2 b27) (neg2 b5) b69

theorem d13246 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 141 ∨ v 177 ∨ v 213 ∨ v 249 ∨ ¬ v 63 ∨ v 6 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b14 : ¬ v 14 := u4x1 h.g4.c360 (neg2 b10) (neg2 b61) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13247 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 71 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b13 : v 13 := u8x0 (d13244 v h) (neg2 b63) b71 b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b63)
  have b59 : ¬ v 59 := u4x2 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b63)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b177 : ¬ v 177 := u3x0 h.g27.c3610 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b72 : ¬ v 72 := u10x0 (d13246 v h) b141 b177 b213 b249 (neg2 b63) b6 (neg2 b61) b75 (neg2 b70)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  exact u19x19 (d13245 v h) b72 (neg2 b18) b47 b46 (neg2 b43) b382 b354 b326 b93 b23 b59 b71 b22 b69 (neg2 b73) (neg2 b5) (neg2 b58) (neg2 b61) (neg2 b1)

theorem d13248 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ v 247 ∨ v 306 ∨ ¬ v 10 ∨ v 13 ∨ v 356 ∨ v 23 ∨ v 354 ∨ v 21 ∨ v 63 ∨ v 245 ∨ v 22 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b180 : ¬ v 180 := fun z => rejected (Or.inl z)
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b127 : ¬ v 127 := u3x1 h.g48.c6797 (neg2 b305) b6
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b265 : ¬ v 265 := u3x0 h.g45.c6468 (neg2 b140) b22
  have b216 : ¬ v 216 := u5x3 h.g43.c5915 b23 b127 b163 b63
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13249 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 156 ∨ v 13 ∨ v 328 ∨ v 356 ∨ v 384 ∨ v 45 ∨ v 23 ∨ v 57 ∨ v 21 ∨ ¬ v 43 ∨ v 63 ∨ v 245 ∨ v 22 ∨ v 113 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : v 67 := u5x3 h.g17.c2159 b41 b45 b46 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b180 : v 180 := u14x0 (d13248 v h) b247 b306 (neg2 b10) b13 b356 b23 b354 b21 b63 b245 b22 b6 (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7447 (neg2 b180) b63
  have b327 : ¬ v 327 := u3x0 h.g50.c6982 (neg2 b180) b63
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b3 : v 3 := u2x0 (d12928 v h) (neg2 b114)
  have b194 : ¬ v 194 := u3x1 h.g51.c7011 (neg2 b331) b2
  exact u7x7 (d10463 v h) (neg2 b11) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)

theorem d13250 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 23 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 71 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b63 : ¬ v 63 := u7x0 (d13247 v h) b71 b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b59 : ¬ v 59 := u7x0 (d12175 v h) b71 (neg2 b43) b72 (neg2 b5) b69 (neg2 b58)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b47 : v 47 := u19x2 (d13245 v h) b72 (neg2 b18) b46 (neg2 b43) b382 b354 b326 b93 b23 b59 b71 b22 b69 (neg2 b73) (neg2 b5) (neg2 b58) (neg2 b61) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  have b87 : ¬ v 87 := u15x5 (d13242 v h) b72 b23 (neg2 b18) b46 (neg2 b43) b13 b71 b22 b69 (neg2 b73) (neg2 b5) (neg2 b58) (neg2 b61) (neg2 b1)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b10 : ¬ v 10 := u21x0 (d13249 v h) b156 b13 b328 b356 b384 b45 b23 b57 b21 (neg2 b43) b63 b245 b22 b113 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b76 : v 76 := u5x4 h.g11.c1174 b6 b10 (neg2 b70) b75
  have b20 : v 20 := u5x0 h.g13.c1515 b21 b22 b23 (neg2 b76)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b26 : ¬ v 26 := u4x0 h.g6.c540 (neg2 b27) (neg2 b42) (neg2 b43)
  exact u7x7 (d12376 v h) b71 b2 b72 b26 (neg2 b27) (neg2 b5) b69

theorem d13251 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 71 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b72 : v 72 := u10x0 (d13250 v h) b23 (neg2 b18) (neg2 b43) b71 b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b56 : v 56 := u5x4 h.g19.c2468 b49 b53 b66 b67
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b24 : ¬ v 24 := u4x1 h.g5.c461 (neg2 b18) (neg2 b50) (neg2 b56)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1489 (neg2 b73) b22 b23 b24
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b79 : ¬ v 79 := u3x1 h.g28.c3743 (neg2 b197) b27
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  exact u5x5 h.g10.c949 b7 b77 b78 b79 (neg2 b68)

theorem d13252 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 156 ∨ ¬ v 23 ∨ v 57 ∨ ¬ v 18 ∨ v 41 ∨ v 195 ∨ ¬ v 17 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b141 : ¬ v 141 := u2x0 (d7943 v h) b13
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13253 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 48 ∨ ¬ v 42 ∨ v 67 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g8.c713 (neg2 b42) (neg2 b48) (neg2 b50)
  exact u5x5 h.g19.c2468 b49 b53 b66 b67 b56

theorem d13254 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 191 ∨ ¬ v 23 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 71 ∨ v 195 ∨ ¬ v 17 ∨ v 69 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b72 : ¬ v 72 := u10x0 (d13252 v h) (neg2 b156) (neg2 b23) b57 (neg2 b18) b41 b195 (neg2 b17) b6 (neg2 b1)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b68 : v 68 := u5x4 h.g17.c2165 b41 b45 b46 b47
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b50 : ¬ v 50 := u9x0 (d13253 v h) (neg2 b48) (neg2 b42) b67 (neg2 b18) (neg2 b17) (neg2 b58) (neg2 b61) b66
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u7x7 (d10463 v h) (neg2 b11) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)

theorem d13255 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 23 ∨ ¬ v 18 ∨ ¬ v 43 ∨ v 71 ∨ v 195 ∨ ¬ v 17 ∨ v 69 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u15x0 (d13254 v h) b191 (neg2 b23) (neg2 b18) (neg2 b43) b71 b195 (neg2 b17) b69 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  exact u5x5 h.g17.c2148 b41 b45 b66 b47 (neg2 b88)

theorem d13256 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 43 ∨ v 71 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b23 : v 23 := u9x0 (d13251 v h) (neg2 b18) (neg2 b43) b71 b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b4 : v 4 := u14x0 (d13255 v h) (neg2 b23) (neg2 b18) (neg2 b43) b71 b195 (neg2 b17) b69 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b14 : ¬ v 14 := u4x1 h.g2.c208 (neg2 b4) (neg2 b18) (neg2 b23)
  have b68 : v 68 := u5x4 h.g10.c1090 b3 b10 b66 b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13257 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 71 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b18 : ¬ v 18 := u8x0 (d13256 v h) (neg2 b43) b71 b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b24 : v 24 := u5x4 h.g12.c1402 b18 (neg2 b73) b22 b71
  have b72 : v 72 := u5x4 h.g12.c1373 b18 b69 b22 b71
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b230 : ¬ v 230 := u3x1 h.g54.c7284 (neg2 b364) b4
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b51 : v 51 := u5x0 h.g19.c2628 b53 b74 b75 b76
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b12 : v 12 := u5x0 h.g41.c5528 b122 b46 b54 b230
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d13258 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 281 ∨ ¬ v 230 ∨ v 283 ∨ ¬ v 73 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b284 : ¬ v 284 := u3x0 h.g47.c6621 (neg2 b230) b18
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d13259 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g37.c4713 b6 b122 b43 (neg2 b199)
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b18 : v 18 := u6x0 (d13258 v h) b281 (neg2 b230) b283 (neg2 b73) (neg2 b158)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b37 : v 37 := u5x1 h.g40.c5317 b21 b163 (neg2 b208) b235
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  exact u9x9 (d10509 v h) (neg2 b230) b346 b374 b290 b82 b345 b373 b289 b34

theorem d13260 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b71 : v 71 := u7x1 (d13257 v h) (neg2 b43) b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  exact u5x5 h.g15.c1752 b27 b29 b30 b75 b76

theorem d13261 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b71 : v 71 := u7x1 (d13257 v h) (neg2 b43) b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b18 : ¬ v 18 := u6x0 (d13260 v h) b6 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b51 : v 51 := u5x0 h.g19.c2628 b53 b74 b75 b76
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  have b55 : v 55 := u5x3 h.g19.c2473 b49 b53 b66 (neg2 b92)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  exact u4x4 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b51) (neg2 b55)

theorem d13262 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b230 : ¬ v 230 := u6x2 (d13258 v h) b18 b281 b283 (neg2 b73) (neg2 b158)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b248 : ¬ v 248 := u3x1 h.g47.c6624 (neg2 b284) b22
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b46 : v 46 := u7x2 (d13176 v h) (neg2 b5) b308 b230 (neg2 b6) (neg2 b11) (neg2 b1)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  exact u5x5 h.g33.c4140 b3 b122 b41 b194 b230

theorem d13264 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 4 ∨ v 10 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : v 67 := u5x3 h.g10.c1094 b3 b10 (neg2 b70) (neg2 b72)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d13265 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 10 ∨ v 22 ∨ v 3 ∨ v 12 ∨ ¬ v 73 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u5x0 (d13264 v h) b4 b10 b3 b2
  have b71 : v 71 := u5x3 h.g12.c1400 b18 (neg2 b73) b22 b72
  have b68 : v 68 := u5x4 h.g10.c1105 b3 b10 b12 (neg2 b71)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13266 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b10 : ¬ v 10 := u9x0 (d13262 v h) (neg2 b73) (neg2 b5) b18 (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b38 : v 38 := u10x9 (d11346 v h) (neg2 b84) b173 b209 b210 b174 b246 b305 b245 (neg2 b70)
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

theorem d13267 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b71 : ¬ v 71 := u6x0 (d13266 v h) b18 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b24 : v 24 := u5x4 h.g12.c1402 b18 (neg2 b73) b22 b71
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2321 b43 b46 b75 b76
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  exact u4x4 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b58) (neg2 b61)

theorem d13268 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 46 ∨ v 87 ∨ v 85 ∨ v 71 ∨ v 69 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u5x4 h.g17.c2187 b42 b69 b46 b71
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d13269 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 87 ∨ v 85 ∨ v 76 ∨ v 71 ∨ ¬ v 4 ∨ v 69 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 75 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : v 42 := u7x0 (d13268 v h) b46 b87 b85 b71 b69 b101
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  exact u5x5 h.g18.c2321 b43 b45 b46 b75 b76

theorem d13270 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b10 : ¬ v 10 := u9x0 (d13262 v h) (neg2 b73) (neg2 b5) b18 (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b4 : v 4 := u8x0 (d13265 v h) b10 b22 b3 b12 (neg2 b73) b18 b2
  have b71 : ¬ v 71 := u6x0 (d13266 v h) b18 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b24 : v 24 := u5x4 h.g12.c1402 b18 (neg2 b73) b22 b71
  have b72 : v 72 := u5x4 h.g12.c1373 b18 b69 b22 b71
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b14 : v 14 := u5x3 h.g10.c1091 b3 b10 b66 (neg2 b72)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b41 : ¬ v 41 := u6x0 (d13267 v h) b18 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b46 : v 46 := u12x0 (d13269 v h) b87 b85 b76 b71 (neg2 b4) b69 (neg2 b6) (neg2 b58) (neg2 b61) b75 b101
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b230 : ¬ v 230 := u8x0 (d9093 v h) b43 b42 b376 b348 b320 b85 (neg2 b199)
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  exact u5x5 h.g42.c5804 b13 b39 b153 b189 b63

theorem d13271 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 9 ∨ v 42 ∨ v 41 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b225 : ¬ v 225 := u5x0 (d10287 v h) b86 b42 b41 b3
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  exact u9x9 (d12766 v h) (neg2 b230) b377 b349 b42 b293 b376 b348 b292 b101

theorem d13272 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 326 ∨ v 93 ∨ v 382 ∨ v 354 ∨ v 22 ∨ v 37 ∨ ¬ v 34 ∨ v 235 ∨ ¬ v 244 ∨ v 5 ∨ v 9 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 41 ∨ ¬ v 58 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b53 : v 53 := u5x3 h.g40.c5159 b9 b37 b153 (neg2 b244)
  have b225 : ¬ v 225 := u3x1 (d10349 v h) (neg2 b189) b41
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b163 : v 163 := u5x2 h.g42.c5591 b22 b127 b54 b235
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  exact u7x7 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93 b59

theorem d13273 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 153 ∨ v 57 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  exact u5x5 (d8702 v h) b57 (neg2 b153) b356 b328 b384

theorem d13274 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 74 ∨ v 5 ∨ ¬ v 45 ∨ ¬ v 46 ∨ v 41 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b3 : v 3 := u7x0 (d13271 v h) b9 b42 b41 (neg2 b58) (neg2 b61) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b62 : ¬ v 62 := u4x3 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b17 : v 17 := u2x1 (d8069 v h) (neg2 b309)
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b354 : ¬ v 354 := u3x0 h.g53.c7206 (neg2 b140) b62
  have b382 : ¬ v 382 := u3x0 h.g56.c7438 (neg2 b140) b62
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b153 : v 153 := u17x0 (d13272 v h) b326 b93 b382 b354 b22 b37 (neg2 b34) b235 (neg2 b244) b5 b9 (neg2 b45) (neg2 b46) b41 (neg2 b58) (neg2 b199)
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b35 : ¬ v 35 := u4x1 h.g8.c680 (neg2 b34) (neg2 b58) (neg2 b59)
  have b225 : v 225 := u5x4 h.g36.c4685 b5 b35 b43 (neg2 b199)
  exact u4x4 (d8512 v h) b41 b43 (neg2 b225) (neg2 b199)

theorem d13275 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 153 ∨ v 34 ∨ v 327 ∨ ¬ v 45 ∨ v 41 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  exact u4x4 (d8512 v h) b41 b43 (neg2 b225) (neg2 b199)

theorem d13276 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 235 ∨ ¬ v 3 ∨ v 62 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b64 : v 64 := u5x4 h.g21.c2919 b59 b73 b62 b75
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x1 h.g9.c757 (neg2 b49) (neg2 b57) (neg2 b58)
  have b56 : ¬ v 56 := u4x1 h.g9.c763 (neg2 b49) (neg2 b57) (neg2 b64)
  exact u5x5 h.g19.c2513 b50 b69 b54 b71 b56

theorem d13277 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 153 ∨ v 57 ∨ v 34 ∨ v 312 ∨ ¬ v 74 ∨ v 12 ∨ ¬ v 3 ∨ v 9 ∨ v 62 ∨ ¬ v 45 ∨ v 41 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b189 : ¬ v 189 := u5x3 h.g33.c4226 b17 b127 b41 b57
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b19 : v 19 := u3x2 h.g49.c6846 (neg2 b311) (neg2 b199)
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  have b163 : ¬ v 163 := u5x1 (d8435 v h) b51 b35 b5 (neg2 b19)
  have b22 : ¬ v 22 := u7x0 (d11918 v h) (neg2 b212) (neg2 b43) (neg2 b18) b62 (neg2 b19) b12
  exact u5x5 h.g42.c5590 b22 b127 b163 (neg2 b212) b62

theorem d13278 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 17 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 34 ∨ v 235 ∨ v 127 ∨ ¬ v 45 ∨ v 41 ∨ ¬ v 18 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b163 : v 163 := u5x2 h.g42.c5591 b22 b127 b54 b235
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d13279 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b3 : v 3 := u7x0 (d13271 v h) b9 b42 b41 (neg2 b58) (neg2 b61) b2
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b34 : ¬ v 34 := u11x0 (d13274 v h) (neg2 b74) b5 (neg2 b45) (neg2 b46) b41 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b57 : ¬ v 57 := u11x0 (d13276 v h) b235 (neg2 b3) b62 b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b153 : ¬ v 153 := u8x1 (d13275 v h) b57 b34 b327 (neg2 b45) b41 (neg2 b61) (neg2 b1)
  have b17 : v 17 := u15x0 (d13277 v h) b153 b57 b34 b312 (neg2 b74) b12 (neg2 b3) b9 b62 (neg2 b45) b41 (neg2 b18) (neg2 b6) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b49 : ¬ v 49 := u15x0 (d13278 v h) (neg2 b17) b382 b354 b326 b93 b34 b235 b127 (neg2 b45) b41 (neg2 b18) (neg2 b61) (neg2 b11) (neg2 b1)
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b269 : ¬ v 269 := u3x0 h.g45.c6501 (neg2 b140) b30
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b267 : v 267 := u5x0 (d12977 v h) b271 b269 b265 b27
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d13280 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 127 ∨ v 153 ∨ v 34 ∨ v 45 ∨ v 41 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b53 : v 53 := u5x3 h.g40.c5285 b21 b127 b45 (neg2 b244)
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b33 : ¬ v 33 := u7x3 (d8423 v h) (neg2 b53) (neg2 b244) b153 (neg2 b1) b189 (neg2 b49)
  have b3 : v 3 := u5x3 (d10437 v h) b33 b41 b34 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d13281 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 9 ∨ v 34 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  exact u5x5 h.g35.c4435 b2 b34 (neg2 b158) b50 b225

theorem d13282 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 153 ∨ v 34 ∨ v 45 ∨ ¬ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b276 : ¬ v 276 := u10x0 (d13280 v h) b127 b153 b34 b45 b41 b21 (neg2 b58) (neg2 b61) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u6x0 (d13281 v h) (neg2 b9) b34 (neg2 b58) (neg2 b61) (neg2 b1)
  have b235 : v 235 := u5x4 h.g40.c5311 b21 (neg2 b136) b45 b53
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b35 : v 35 := u5x1 h.g36.c4668 b5 b153 (neg2 b199) (neg2 b235)
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  have b67 : v 67 := u5x3 h.g17.c2143 b41 b45 b66 b48
  have b47 : v 47 := u5x3 h.g17.c2149 b41 b45 b66 b48
  have b329 : v 329 := u5x1 h.g51.c7025 (neg2 b67) b330 b331 b332
  have b13 : ¬ v 13 := u4x1 h.g1.c138 (neg2 b11) (neg2 b46) (neg2 b47)
  have b144 : v 144 := u2x1 h.g50.c6993 (neg2 b329)
  exact u2x2 (d8052 v h) (neg2 b144) b13

theorem d13283 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 34 ∨ v 45 ∨ ¬ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u13x0 (d13282 v h) b153 b34 b45 (neg2 b46) b69 b41 b71 b21 (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b194 : ¬ v 194 := u5x3 h.g34.c4423 b2 b34 b153 b225
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b230 : v 230 := u5x4 h.g33.c4140 b3 b122 b41 b194
  exact u9x9 (d10509 v h) (neg2 b230) b346 b374 b290 b82 b345 b373 b289 b34

theorem d13284 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 127 ∨ v 34 ∨ v 45 ∨ v 41 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b53 : v 53 := u5x3 h.g40.c5284 b21 b127 b45 b235
  exact u4x4 h.g9.c766 (neg2 b50) (neg2 b53) (neg2 b58) (neg2 b61)

theorem d13285 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 327 ∨ ¬ v 153 ∨ ¬ v 18 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u3x1 (d12923 v h) (neg2 b189) (neg2 b153)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d13286 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 191 ∨ v 54 ∨ ¬ v 49 ∨ v 230 ∨ ¬ v 43 ∨ ¬ v 153 ∨ v 45 ∨ v 69 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  have b72 : v 72 := u5x4 h.g19.c2511 b50 b69 b54 b71
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  exact u3x3 h.g28.c3712 (neg2 b192) (neg2 b87) b42

theorem d13287 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u9x0 (d13279 v h) (neg2 b46) b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : v 153 := u13x0 (d13283 v h) b34 b45 (neg2 b46) b69 b41 b71 b21 (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b43 : v 43 := u9x0 (d13284 v h) b127 b34 b45 b41 b21 (neg2 b58) (neg2 b61) (neg2 b1)
  have b189 : ¬ v 189 := u5x0 (d13285 v h) b327 (neg2 b153) (neg2 b18) (neg2 b58)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b49 : v 49 := u3x2 (d9547 v h) (neg2 b153) (neg2 b225)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b17 : ¬ v 17 := u15x0 (d13286 v h) b191 b54 (neg2 b49) b230 (neg2 b43) (neg2 b153) b45 b69 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u5x4 h.g19.c2592 b51 b73 b54 b75
  have b92 : ¬ v 92 := u5x4 h.g19.c2593 b51 b73 b54 b75
  have b67 : v 67 := u5x3 h.g12.c1329 b17 b21 b66 (neg2 b76)
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  exact u5x5 (d13177 v h) b5 b196 (neg2 b67) b198 (neg2 b199)

theorem d13290 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 17 ∨ v 155 ∨ v 196 ∨ v 5 ∨ v 45 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b92 : ¬ v 92 := u5x4 h.g19.c2512 b50 b69 b54 b71
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b68 : v 68 := u5x4 h.g17.c2141 b41 b45 b66 b67
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  exact u3x3 h.g25.c3480 (neg2 b156) (neg2 b91) b50

theorem d13291 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 155 ∨ v 196 ∨ v 5 ∨ ¬ v 34 ∨ v 45 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b49 : ¬ v 49 := u12x0 (d13290 v h) (neg2 b17) b155 b196 b5 b45 b69 b41 b71 (neg2 b18) (neg2 b11) (neg2 b1)
  have b3 : v 3 := u5x0 h.g33.c4148 b122 b41 b49 b57
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b20 : v 20 := u5x0 h.g13.c1492 b21 b78 b79 b24
  exact u8x8 (d12290 v h) (neg2 b34) (neg2 b61) (neg2 b18) (neg2 b20) b80 b79 b78 (neg2 b58)

theorem d13292 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 34 ∨ v 45 ∨ ¬ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b5 : ¬ v 5 := u4x0 h.g1.c128 (neg2 b11) (neg2 b43) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b43) (neg2 b46)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b17 : ¬ v 17 := u14x0 (d13291 v h) b155 b196 b5 (neg2 b34) b45 b69 b41 b71 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d13293 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 74 ∨ v 17 ∨ v 225 ∨ v 37 ∨ ¬ v 34 ∨ v 45 ∨ ¬ v 46 ∨ v 41 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 h.g1.c128 (neg2 b11) (neg2 b43) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b43) (neg2 b46)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b235 : ¬ v 235 := u3x1 h.g49.c6854 (neg2 b312) b19
  have b53 : v 53 := u5x3 h.g40.c5284 b21 b127 b45 b235
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d13294 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 225 ∨ v 37 ∨ ¬ v 34 ∨ v 45 ∨ ¬ v 46 ∨ v 41 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b43 : ¬ v 43 := u14x0 (d13293 v h) (neg2 b74) b17 b225 b37 (neg2 b34) b45 (neg2 b46) b41 b21 (neg2 b18) (neg2 b6) (neg2 b11) (neg2 b1)
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b53 : v 53 := u5x3 h.g41.c5338 b21 b37 b45 b235
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d13295 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 53 ∨ v 57 ∨ v 225 ∨ v 37 ∨ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49) (neg2 b53)

theorem d13296 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 17 ∨ v 225 ∨ ¬ v 34 ∨ v 45 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b3 : v 3 := u7x0 (d13295 v h) (neg2 b53) b57 b225 b37 b41 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : v 155 := u14x1 (d13291 v h) (neg2 b17) b196 b5 (neg2 b34) b45 b69 b41 b71 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  exact u3x3 h.g25.c3468 (neg2 b155) (neg2 b70) b4

theorem d13297 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b45 : ¬ v 45 := u9x0 (d13279 v h) (neg2 b46) b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b34 : v 34 := u9x0 (d13287 v h) (neg2 b46) b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b225 : ¬ v 225 := u14x0 (d13292 v h) (neg2 b34) b45 (neg2 b46) b69 b41 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b17 : v 17 := u13x0 (d13294 v h) b225 b37 (neg2 b34) b45 (neg2 b46) b41 b21 (neg2 b18) (neg2 b6) (neg2 b11) b107 (neg2 b1)
  have b53 : ¬ v 53 := u14x0 (d13296 v h) (neg2 b17) b225 (neg2 b34) b45 b69 b41 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b235 : v 235 := u5x4 h.g41.c5338 b21 b37 b45 b53
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b5 : ¬ v 5 := u4x0 h.g1.c128 (neg2 b11) (neg2 b43) (neg2 b46)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  exact u14x14 (d13291 v h) (neg2 b17) b155 b196 b5 (neg2 b34) b45 b69 b41 b71 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)

theorem d13298 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 34 ∨ v 45 ∨ ¬ v 17 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  exact u14x14 (d13291 v h) (neg2 b17) b155 b196 b5 (neg2 b34) b45 b69 b41 b71 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)

theorem d13299 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 45 ∨ ¬ v 17 ∨ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b5 : v 5 := u13x0 (d13298 v h) (neg2 b34) b45 (neg2 b17) b69 b41 b71 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b62 : v 62 := u5x4 h.g41.c5530 b12 b122 b46 b54
  have b72 : v 72 := u5x4 h.g19.c2511 b50 b69 b54 b71
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b4 : v 4 := u5x0 (d11181 v h) (neg2 b72) (neg2 b194) b3 b12
  have b225 : v 225 := u5x4 h.g39.c5152 b9 b37 b153 b189
  exact u6x6 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)

theorem d13300 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 34 ∨ v 57 ∨ v 46 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b230 : ¬ v 230 := u5x4 h.g35.c4433 b2 b34 (neg2 b158) (neg2 b194)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g42.c5582 b12 b38 b46 b54 b230

theorem d13301 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 57 ∨ ¬ v 17 ∨ v 69 ∨ v 41 ∨ v 71 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b3 : v 3 := u5x0 h.g33.c4148 b122 b41 b49 b57
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b20 : v 20 := u5x0 h.g13.c1492 b21 b78 b79 b24
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17) (neg2 b20)

theorem d13302 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 17 ∨ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b49 : v 49 := u10x0 (d13301 v h) b57 (neg2 b17) b69 b41 b71 b21 (neg2 b18) (neg2 b11) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b34 : ¬ v 34 := u14x0 (d13299 v h) b45 (neg2 b17) b46 b69 b41 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b5 : ¬ v 5 := u8x0 (d13300 v h) b34 b57 b46 b41 (neg2 b6) (neg2 b11) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b155 : v 155 := u12x2 (d13290 v h) (neg2 b49) (neg2 b17) b196 b5 b45 b69 b41 b71 (neg2 b18) (neg2 b11) (neg2 b1)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  exact u3x3 (d13133 v h) (neg2 b155) (neg2 b106) b101

theorem d13303 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b49 : v 49 := u10x0 (d13301 v h) b57 (neg2 b17) b69 b41 b71 b21 (neg2 b18) (neg2 b11) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b92 : ¬ v 92 := u5x4 h.g19.c2512 b50 b69 b54 b71
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b45 : v 45 := u13x0 (d13302 v h) (neg2 b17) b46 b69 b41 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u5x4 h.g17.c2187 b42 b69 b46 b71
  have b87 : v 87 := u7x2 (d13268 v h) b42 b46 b85 b71 b69 b101
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13304 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b46 : ¬ v 46 := u8x0 (d13297 v h) b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b17 : ¬ v 17 := u12x0 (d13303 v h) b46 b69 b41 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b88 : ¬ v 88 := u5x4 h.g17.c2187 b42 b69 b46 b71
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b87 : v 87 := u7x2 (d13268 v h) b42 b46 b85 b71 b69 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b64 : ¬ v 64 := u4x3 h.g8.c753 (neg2 b45) (neg2 b48) (neg2 b61)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b59 : ¬ v 59 := u4x2 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b61)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b94 : ¬ v 94 := u5x2 h.g21.c2908 b59 b73 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2919 b59 b73 b75 b64
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b54 : v 54 := u5x3 h.g41.c5528 b12 b122 b46 b230
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d13305 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 54 ∨ ¬ v 49 ∨ v 17 ∨ v 21 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b92 : ¬ v 92 := u5x4 h.g19.c2593 b51 b73 b54 b75
  have b76 : v 76 := u5x4 h.g19.c2592 b51 b73 b54 b75
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b67 : v 67 := u5x3 h.g12.c1329 b17 b21 b66 (neg2 b76)
  exact u5x5 (d13177 v h) b5 b196 (neg2 b67) b198 (neg2 b199)

theorem d13306 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 45 ∨ v 17 ∨ v 46 ∨ v 69 ∨ v 41 ∨ v 71 ∨ v 21 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2165 b41 b45 b46 b68
  have b87 : ¬ v 87 := u5x3 h.g17.c2144 b41 b45 b66 b68
  have b42 : ¬ v 42 := u4x2 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b47)
  exact u7x7 (d13268 v h) b42 b46 b87 b85 b71 b69 b101

theorem d13307 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 192 ∨ v 42 ∨ v 76 ∨ v 193 ∨ v 17 ∨ v 41 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b3 : ¬ v 3 := u8x0 (d13305 v h) b54 (neg2 b49) b17 b21 (neg2 b6) b75 (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b51 : v 51 := u5x0 h.g19.c2592 b73 b54 b75 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c142 (neg2 b1) (neg2 b49) (neg2 b51)
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b4 : ¬ v 4 := u8x1 (d10738 v h) (neg2 b6) b5 b41 (neg2 b34) b153 b3 (neg2 b199)
  have b191 : v 191 := u5x2 h.g28.c3722 (neg2 b194) b190 b192 b193
  exact u3x3 h.g28.c3700 (neg2 b191) (neg2 b70) b4

theorem d13308 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b46 : ¬ v 46 := u8x0 (d13297 v h) b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b17 : ¬ v 17 := u12x0 (d13303 v h) b46 b69 b41 b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b45 : ¬ v 45 := u8x0 (d13304 v h) b69 b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b68 : v 68 := u10x0 (d13306 v h) b45 b17 b46 b69 b41 b71 b21 (neg2 b18) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b48 : v 48 := u5x4 h.g17.c2146 b41 b45 b66 (neg2 b87)
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b42 : ¬ v 42 := u4x2 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b48)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b57 : v 57 := u11x0 (d13307 v h) b192 b42 b76 b193 b17 b41 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : v 3 := u7x0 (d13271 v h) b9 b42 b41 (neg2 b58) (neg2 b61) b2
  have b59 : v 59 := u5x0 h.g21.c2919 b73 b62 b75 b64
  exact u4x4 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57) (neg2 b59)

theorem d13314 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 45 ∨ ¬ v 42 ∨ v 17 ∨ v 41 ∨ v 21 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b48 : v 48 := u5x4 h.g17.c2146 b41 b45 b66 (neg2 b87)
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  exact u4x4 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b42) (neg2 b48)

theorem d13315 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 17 ∨ v 155 ∨ v 41 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b156 : ¬ v 156 := u8x0 (d13314 v h) b45 (neg2 b42) b17 b41 b21 (neg2 b18) b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  exact u4x4 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42) (neg2 b47)

theorem d13316 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u8x8 (d13305 v h) (neg2 b3) b54 (neg2 b49) b17 b21 (neg2 b6) b75 (neg2 b1)

theorem d13317 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b49 : ¬ v 49 := u7x0 (d13316 v h) b17 (neg2 b3) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b57 : v 57 := u4x1 (d8019 v h) b41 b49 b17
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d13318 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 270 ∨ v 27 ∨ v 30 ∨ v 311 ∨ v 278 ∨ ¬ v 74 ∨ v 310 ∨ v 265 ∨ v 275 ∨ ¬ v 69 ∨ v 21 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b269 : ¬ v 269 := u3x0 h.g45.c6501 (neg2 b140) b30
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u5x0 (d12977 v h) b271 b269 b265 b27
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b7 : v 7 := u3x2 h.g46.c6557 (neg2 b276) (neg2 b240)
  have b279 : ¬ v 279 := u2x0 h.g46.c6578 b208
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  exact u3x3 h.g46.c6590 (neg2 b280) (neg2 b240) b8

theorem d13319 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b136 : v 136 := u13x0 (d13318 v h) b270 b27 b30 b311 b278 (neg2 b74) b310 b265 b275 (neg2 b69) b21 (neg2 b1)
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b269 : ¬ v 269 := u4x1 (d9776 v h) (neg2 b136) (neg2 b25) (neg2 b1)
  have b272 : ¬ v 272 := u6x0 (d11165 v h) b309 b19 (neg2 b74) b310 b30
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d13320 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 49 ∨ v 19 ∨ ¬ v 74 ∨ v 12 ∨ v 21 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b235 : ¬ v 235 := u3x1 h.g49.c6854 (neg2 b312) b19
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  exact u5x5 h.g40.c5311 b21 (neg2 b136) b45 b53 b235

theorem d13321 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 9 ∨ ¬ v 53 ∨ v 10 ∨ ¬ v 59 ∨ ¬ v 163 ∨ ¬ v 244 ∨ v 50 ∨ ¬ v 49 ∨ v 189 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : v 194 := u5x3 h.g40.c5198 b10 b122 b45 (neg2 b244)
  have b37 : v 37 := u5x1 h.g40.c5171 b9 b45 b189 (neg2 b244)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b33 : ¬ v 33 := u4x0 h.g7.c648 (neg2 b37) (neg2 b49) (neg2 b53)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d13322 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b69 : v 69 := u7x0 (d13308 v h) b41 b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u7x0 (d13317 v h) (neg2 b3) b41 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b25 : ¬ v 25 := u9x0 (d13319 v h) (neg2 b17) (neg2 b74) (neg2 b69) b21 (neg2 b18) (neg2 b6) (neg2 b11) (neg2 b1)
  have b189 : ¬ v 189 := u4x3 (d8043 v h) b25 b57 b41
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b136 : ¬ v 136 := u9x0 (d13320 v h) (neg2 b49) b19 (neg2 b74) b12 b21 (neg2 b61) (neg2 b11) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b163 : v 163 := u5x2 h.g42.c5591 b22 b127 b54 b235
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b365 : ¬ v 365 := u3x0 h.g54.c7297 (neg2 b140) b22
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b53 : v 53 := u5x1 h.g20.c2646 b51 b54 b75 b76
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b45 : v 45 := u13x0 (d13321 v h) b9 (neg2 b53) b10 (neg2 b59) (neg2 b163) (neg2 b244) b50 (neg2 b49) b189 (neg2 b58) (neg2 b61) b2
  have b34 : ¬ v 34 := u11x0 (d13274 v h) (neg2 b74) b5 (neg2 b45) (neg2 b46) b41 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  exact u15x15 (d13278 v h) (neg2 b49) (neg2 b17) b382 b354 b326 b93 b34 b235 b127 (neg2 b45) b41 (neg2 b18) (neg2 b61) (neg2 b11) (neg2 b1)

theorem d13323 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 292 ∨ ¬ v 49 ∨ v 42 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b230 : v 230 := u7x3 (d9998 v h) (neg2 b11) (neg2 b6) (neg2 b41) (neg2 b49) (neg2 b5) (neg2 b1)
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  exact u9x9 (d12766 v h) (neg2 b230) b377 b349 b42 b293 b376 b348 b292 b101

theorem d13324 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 50 ∨ v 54 ∨ ¬ v 49 ∨ v 42 ∨ v 46 ∨ ¬ v 41 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b56 : v 56 := u5x4 h.g19.c2513 b50 b69 b54 b71
  exact u4x4 h.g8.c707 (neg2 b41) (neg2 b48) (neg2 b49) (neg2 b56)

theorem d13325 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 5 ∨ ¬ v 49 ∨ v 42 ∨ v 22 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b127 : ¬ v 127 := u8x0 (d13323 v h) b292 (neg2 b49) b42 (neg2 b41) (neg2 b6) (neg2 b11) (neg2 b1)
  have b235 : v 235 := u5x4 h.g42.c5609 b22 b127 b46 b54
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13326 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 71 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b69 : v 69 := u8x0 (d13324 v h) b50 b54 (neg2 b49) b42 b46 (neg2 b41) b71
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b136 : v 136 := u9x0 (d13325 v h) b5 (neg2 b49) b42 b22 (neg2 b41) (neg2 b6) (neg2 b11) (neg2 b1)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  exact u9x9 (d13320 v h) (neg2 b136) (neg2 b49) b19 (neg2 b74) b12 b21 (neg2 b61) (neg2 b11) (neg2 b1)

theorem d13327 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 54 ∨ v 155 ∨ v 22 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b230 : v 230 := u5x4 h.g41.c5528 b12 b122 b46 b54
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b235 : v 235 := u5x4 h.g42.c5609 b22 b127 b46 b54
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b136 : ¬ v 136 := u8x0 (d10539 v h) b349 b377 b155 b43 (neg2 b41) (neg2 b235) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d13328 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 8 ∨ ¬ v 168 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g4.c355 (neg2 b8) (neg2 b10) (neg2 b61)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d13329 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 10 ∨ v 42 ∨ v 46 ∨ v 71 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b88 : ¬ v 88 := u5x4 h.g17.c2187 b42 b69 b46 b71
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b67 : v 67 := u5x3 h.g10.c1085 b3 b10 b66 (neg2 b72)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d13330 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 25 ∨ ¬ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b49 : ¬ v 49 := u11x0 (d13326 v h) (neg2 b17) (neg2 b41) b71 b21 (neg2 b18) (neg2 b6) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b10 : ¬ v 10 := u10x0 (d13328 v h) (neg2 b8) (neg2 b168) b382 b354 b326 b93 (neg2 b6) (neg2 b61) (neg2 b199)
  have b3 : v 3 := u6x0 (d13329 v h) b10 b42 b46 b71 b2
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b266 : ¬ v 266 := u5x0 (d12779 v h) b261 (neg2 b168) (neg2 b3) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b54 : v 54 := u8x1 (d13327 v h) (neg2 b3) b155 b22 (neg2 b41) (neg2 b6) (neg2 b11) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b67 : ¬ v 67 := u7x0 (d13198 v h) b160 b43 b155 b196 b5 (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b62 : ¬ v 62 := u4x3 h.g9.c779 (neg2 b53) (neg2 b54) (neg2 b61)
  have b30 : ¬ v 30 := u4x1 h.g7.c583 (neg2 b29) (neg2 b53) (neg2 b54)
  exact u5x5 h.g42.c5686 b30 b132 b46 b204 b62

theorem d13331 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 17 ∨ v 46 ∨ ¬ v 41 ∨ v 21 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b76 : v 76 := u5x4 h.g18.c2267 b43 b73 b46 b75
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b67 : v 67 := u5x3 h.g12.c1329 b17 b21 b66 (neg2 b76)
  exact u7x7 (d13198 v h) (neg2 b67) b160 b43 b155 b196 b5 (neg2 b1)

theorem d13332 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 17 ∨ v 46 ∨ ¬ v 41 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b3 : ¬ v 3 := u8x0 (d13331 v h) b17 b46 (neg2 b41) b21 (neg2 b6) b75 (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b42 : v 42 := u5x0 h.g17.c2187 b69 b46 b71 (neg2 b88)
  have b43 : v 43 := u5x0 h.g18.c2268 b73 b46 b75 (neg2 b88)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g5.c432 (neg2 b18) (neg2 b23) (neg2 b42)
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b44 : v 44 := u5x0 h.g19.c2409 b45 b46 b47 (neg2 b88)
  have b7 : ¬ v 7 := u4x1 h.g1.c115 (neg2 b1) (neg2 b41) (neg2 b44)
  have b8 : ¬ v 8 := u4x1 h.g3.c294 (neg2 b6) (neg2 b43) (neg2 b44)
  have b110 : v 110 := u4x1 (d10343 v h) (neg2 b67) b7 b5
  exact u3x3 h.g22.c3170 (neg2 b110) (neg2 b70) b8

theorem d13333 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u6x0 (d13322 v h) b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b67 : ¬ v 67 := u11x0 (d13332 v h) b17 b46 (neg2 b41) b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) b75 (neg2 b1)
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b56 : ¬ v 56 := u4x3 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50)
  have b49 : v 49 := u5x0 h.g19.c2471 b53 b66 (neg2 b91) b56
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d13334 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 26 ∨ v 30 ∨ ¬ v 25 ∨ v 42 ∨ v 46 ∨ ¬ v 41 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d13335 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b41 : v 41 := u6x0 (d13322 v h) b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b17 : v 17 := u6x0 (d13333 v h) b71 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b25 : v 25 := u11x1 (d13330 v h) (neg2 b17) (neg2 b41) b71 (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b11) b107 (neg2 b1)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b69 : v 69 := u8x0 (d13334 v h) b26 b30 (neg2 b25) b42 b46 (neg2 b41) b71
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : ¬ v 74 := u9x2 (d13319 v h) (neg2 b25) (neg2 b17) (neg2 b69) b21 (neg2 b18) (neg2 b6) (neg2 b11) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d13336 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 25 ∨ ¬ v 17 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : ¬ v 74 := u9x2 (d13319 v h) (neg2 b25) (neg2 b17) (neg2 b69) b21 (neg2 b18) (neg2 b6) (neg2 b11) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d13337 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 69 ∨ v 26 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 71 ∨ ¬ v 6 ∨ v 112 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d13340 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ ¬ v 77 ∨ v 69 ∨ v 30 ∨ ¬ v 25 ∨ v 42 ∨ v 22 ∨ ¬ v 17 ∨ v 46 ∨ ¬ v 41 ∨ v 21 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b76 : v 76 := u5x4 h.g15.c1725 b27 (neg2 b77) b30 b75
  have b32 : v 32 := u5x4 h.g15.c1727 b27 (neg2 b77) b30 b75
  have b23 : v 23 := u5x3 h.g13.c1515 b20 b21 b22 (neg2 b76)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  exact u5x5 h.g17.c2194 b42 b69 b46 b47 b48

theorem d13341 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 69 ∨ v 26 ∨ v 30 ∨ ¬ v 25 ∨ v 42 ∨ v 22 ∨ ¬ v 17 ∨ v 46 ∨ ¬ v 41 ∨ v 21 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b27 : v 27 := u13x0 (d13340 v h) b20 (neg2 b77) b69 b30 (neg2 b25) b42 b22 (neg2 b17) b46 (neg2 b41) b21 b75
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  have b76 : v 76 := u5x4 h.g18.c2267 b43 b73 b46 b75
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b79 : v 79 := u5x3 h.g13.c1509 b20 b21 b22 (neg2 b76)
  exact u5x5 h.g14.c1622 b26 b69 b30 (neg2 b79) b32

theorem d13342 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : ¬ v 69 := u9x0 (d13336 v h) (neg2 b25) (neg2 b17) b21 (neg2 b18) (neg2 b6) (neg2 b11) b107 (neg2 b1)
  have b105 : ¬ v 105 := u9x0 (d13337 v h) b69 b26 b30 (neg2 b25) (neg2 b71) (neg2 b6) b112 (neg2 b1)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b109 : ¬ v 109 := u13x0 (d13341 v h) b69 b26 b30 (neg2 b25) b42 b22 (neg2 b17) b46 (neg2 b41) b21 b75 (neg2 b1)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b32 : v 32 := u5x4 h.g14.c1622 b26 b69 b30 (neg2 b79)
  have b72 : v 72 := u5x4 h.g14.c1620 b26 b69 b30 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  exact u5x5 h.g10.c1085 b3 b10 b66 b67 (neg2 b72)

theorem d13344 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 32 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 71 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b16 : ¬ v 16 := u4x1 h.g2.c237 (neg2 b4) (neg2 b26) (neg2 b32)
  exact u5x5 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71) b16

theorem d13345 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 26 ∨ v 25 ∨ v 22 ∨ ¬ v 17 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 71 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x1 h.g7.c598 (neg2 b26) (neg2 b58) (neg2 b61)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b24 : ¬ v 24 := u4x1 h.g4.c377 (neg2 b18) (neg2 b26) (neg2 b32)
  have b4 : ¬ v 4 := u9x0 (d13344 v h) (neg2 b32) (neg2 b26) (neg2 b17) (neg2 b71) (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b70)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b79 : ¬ v 79 := u5x3 h.g13.c1575 b25 b29 b66 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b20 : v 20 := u5x0 h.g13.c1510 b21 b22 b79 b24
  have b44 : v 44 := u5x0 h.g18.c2349 b77 b46 b79 (neg2 b88)
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d13347 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 69 ∨ v 25 ∨ v 22 ∨ ¬ v 17 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 71 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b29 : ¬ v 29 := u4x1 h.g7.c598 (neg2 b26) (neg2 b58) (neg2 b61)
  have b32 : ¬ v 32 := u12x0 (d13345 v h) (neg2 b26) b25 b22 (neg2 b17) b46 (neg2 b41) (neg2 b71) (neg2 b18) (neg2 b58) (neg2 b61) b2
  have b31 : v 31 := u5x3 h.g13.c1580 b25 b29 b66 b32
  have b67 : v 67 := u5x3 h.g13.c1574 b25 b29 b66 b32
  have b79 : ¬ v 79 := u5x3 h.g13.c1577 b25 b29 b66 b32
  have b23 : ¬ v 23 := u4x1 h.g4.c376 (neg2 b18) (neg2 b26) (neg2 b31)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b47 : v 47 := u5x3 h.g17.c2193 b42 b69 b46 (neg2 b88)
  have b44 : v 44 := u5x0 h.g18.c2349 b77 b46 b79 (neg2 b88)
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b27 : v 27 := u5x0 h.g15.c1745 b29 (neg2 b78) b75 b32
  have b43 : ¬ v 43 := u4x2 h.g6.c549 (neg2 b27) (neg2 b31) (neg2 b47)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b73 : v 73 := u5x1 h.g18.c2268 b43 b46 b75 (neg2 b88)
  have b24 : v 24 := u5x4 h.g13.c1489 b20 (neg2 b73) b22 b23
  exact u4x4 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17) (neg2 b24)

theorem d13348 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 25 ∨ v 22 ∨ ¬ v 17 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 71 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : ¬ v 26 := u13x0 (d13347 v h) b69 b25 b22 (neg2 b17) b46 (neg2 b41) (neg2 b71) (neg2 b18) (neg2 b58) (neg2 b61) b75 (neg2 b1)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b47 : v 47 := u5x3 h.g17.c2193 b42 b69 b46 (neg2 b88)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b20 : v 20 := u5x0 h.g13.c1496 b21 b78 b23 b80
  exact u4x4 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17) (neg2 b20)

theorem d13349 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b25 : ¬ v 25 := u7x0 (d13342 v h) (neg2 b17) (neg2 b41) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b69 : v 69 := u12x0 (d13348 v h) b25 b22 (neg2 b17) b46 (neg2 b41) (neg2 b71) (neg2 b18) (neg2 b58) (neg2 b61) b75 (neg2 b1)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b140 : v 140 := u8x1 (d11143 v h) (neg2 b71) b245 b209 b211 b247 b176 b12
  exact u4x4 h.g24.c3374 (neg2 b140) b137 b138 b139

theorem d13350 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 17 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 71 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b3 : ¬ v 3 := u8x0 (d13331 v h) b17 b46 (neg2 b41) b21 (neg2 b6) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : v 67 := u5x3 h.g12.c1328 b17 b21 b66 b68
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b43 : v 43 := u5x0 h.g18.c2268 b73 b46 b75 (neg2 b88)
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d13351 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b17 : ¬ v 17 := u6x0 (d13349 v h) (neg2 b41) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b3 : ¬ v 3 := u8x0 (d13331 v h) b17 b46 (neg2 b41) b21 (neg2 b6) b75 (neg2 b1)
  have b156 : v 156 := u11x0 (d13350 v h) b17 b46 (neg2 b41) (neg2 b71) b21 (neg2 b6) (neg2 b58) (neg2 b61) b75 (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b16 : ¬ v 16 := u4x1 h.g2.c209 (neg2 b4) (neg2 b18) (neg2 b24)
  exact u5x5 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71) b16

theorem d13352 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d13351 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b3 : ¬ v 3 := u7x1 (d13317 v h) b17 b41 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b42 : ¬ v 42 := u8x0 (d13315 v h) b17 b155 b41 (neg2 b18) (neg2 b58) (neg2 b61) b2
  have b9 : v 9 := u7x1 (d13271 v h) b3 b42 b41 (neg2 b58) (neg2 b61) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  exact u11x11 (d13307 v h) b57 b192 b42 b76 b193 b17 b41 (neg2 b58) (neg2 b11) b75 (neg2 b1)

theorem d13353 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d13351 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : ¬ v 3 := u7x1 (d13317 v h) b17 b41 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b42 : ¬ v 42 := u8x0 (d13315 v h) b17 b155 b41 (neg2 b18) (neg2 b58) (neg2 b61) b2
  have b9 : v 9 := u7x1 (d13271 v h) b3 b42 b41 (neg2 b58) (neg2 b61) b2
  have b156 : ¬ v 156 := u6x0 (d13352 v h) b17 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u6x6 (d11220 v h) (neg2 b71) b41 b4 b122 b3 b12

theorem d13354 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 42 ∨ v 68 ∨ v 41 ∨ ¬ v 71 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b9 : v 9 := u7x1 (d13271 v h) b3 b42 b41 (neg2 b58) (neg2 b61) b2
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u6x6 (d11220 v h) (neg2 b71) b41 b4 b122 b3 b12

theorem d13355 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 196 ∨ v 194 ∨ v 230 ∨ ¬ v 3 ∨ v 160 ∨ v 155 ∨ v 68 ∨ v 57 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b43 : v 43 := u7x2 (d13198 v h) (neg2 b67) b160 b155 b196 b5 (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d13356 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 68 ∨ v 156 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b17 : v 17 := u5x0 (d13353 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b41 : ¬ v 41 := u5x0 (d13351 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b3 : v 3 := u9x0 (d13354 v h) b42 b68 b41 (neg2 b71) (neg2 b58) (neg2 b61) (neg2 b11) b2
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b10 : ¬ v 10 := u12x0 (d13355 v h) b196 b194 b230 (neg2 b3) b160 b155 b68 b57 (neg2 b6) (neg2 b61) (neg2 b1)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b34 : ¬ v 34 := u11x0 (d13274 v h) (neg2 b74) b5 (neg2 b45) (neg2 b46) b41 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b11) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b49 : ¬ v 49 := u15x0 (d13278 v h) (neg2 b17) b382 b354 b326 b93 b34 b235 b127 (neg2 b45) b41 (neg2 b18) (neg2 b61) (neg2 b11) (neg2 b1)
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b137 : v 137 := u4x1 h.g24.c3374 (neg2 b140) b138 b139
  have b73 : v 73 := u5x1 h.g14.c1698 b27 b30 b75 b76
  exact u3x3 h.g24.c3353 (neg2 b137) (neg2 b73) b22

theorem d13357 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 47 ∨ ¬ v 67 ∨ ¬ v 42 ∨ v 156 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c432 (neg2 b18) (neg2 b42) (neg2 b47)
  have b63 : ¬ v 63 := u4x3 h.g8.c740 (neg2 b42) (neg2 b47) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b43 : v 43 := u7x2 (d13198 v h) (neg2 b67) b160 b155 b196 b5 (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b59 : ¬ v 59 := u4x3 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b58)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b55 : ¬ v 55 := u4x3 h.g8.c712 (neg2 b42) (neg2 b47) (neg2 b50)
  exact u5x5 h.g43.c5918 b23 b127 b163 b55 b63

theorem d13358 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 156 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b17 : v 17 := u5x0 (d13353 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b41 : ¬ v 41 := u5x0 (d13351 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b42 : v 42 := u7x0 (d13356 v h) b68 b156 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b3 : ¬ v 3 := u11x0 (d13357 v h) (neg2 b47) (neg2 b67) (neg2 b42) b156 (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b58) b107 (neg2 b1)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  exact u3x3 h.g26.c3488 (neg2 b157) (neg2 b92) b50

theorem d13359 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 71 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 75 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  exact u5x5 h.g18.c2312 b43 b45 (neg2 b86) b75 b76

theorem d13360 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 71 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b225 : ¬ v 225 := u6x0 (d10728 v h) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d13361 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b6 : v 6 := u5x0 (d13261 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u5x0 (d13270 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b71 : v 71 := u5x0 (d13335 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d13351 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b17 : v 17 := u5x0 (d13353 v h) (neg2 b58) (neg2 b11) b75 (neg2 b1)
  have b155 : ¬ v 155 := u8x0 (d13359 v h) (neg2 b71) b21 (neg2 b6) (neg2 b58) (neg2 b61) b75 b101
  have b156 : ¬ v 156 := u9x0 (d13360 v h) (neg2 b17) b41 (neg2 b71) (neg2 b18) (neg2 b6) (neg2 b58) (neg2 b61) (neg2 b1)
  have b68 : v 68 := u6x0 (d13358 v h) b156 (neg2 b58) (neg2 b11) b75 (neg2 b1)
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13362 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 41 ∨ ¬ v 4 ∨ ¬ v 6 ∨ v 95 ∨ ¬ v 18 ∨ ¬ v 68 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b15 : v 15 := u8x3 (d13147 v h) b95 b3 b94 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b55 : v 55 := u5x3 h.g19.c2519 b50 b69 b54 b56
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  exact u5x5 h.g20.c2844 b58 b69 b62 b63 b64

theorem d13363 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 73 ∨ v 41 ∨ ¬ v 4 ∨ ¬ v 6 ∨ v 95 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b15 : v 15 := u8x3 (d13147 v h) b95 b3 b94 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b51 : v 51 := u5x0 h.g19.c2594 b73 b54 b75 b56
  have b5 : v 5 := u8x2 (d10738 v h) (neg2 b6) (neg2 b4) b41 (neg2 b34) b153 b3 (neg2 b199)
  exact u4x4 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49) (neg2 b51)

theorem d13364 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 156 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b17 : ¬ v 17 := u10x0 (d13362 v h) b41 (neg2 b4) (neg2 b6) b95 (neg2 b18) (neg2 b68) b58 (neg2 b11) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : v 3 := u10x0 (d13363 v h) b73 b41 (neg2 b4) (neg2 b6) b95 (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  exact u4x4 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49) (neg2 b50)

theorem d13365 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 87 ∨ ¬ v 68 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  exact u3x3 h.g28.c3745 (neg2 b197) (neg2 b87) b43

theorem d13366 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 156 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b41 : v 41 := u9x0 (d13364 v h) (neg2 b4) (neg2 b6) (neg2 b156) (neg2 b18) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b3 : ¬ v 3 := u7x0 (d13365 v h) (neg2 b41) (neg2 b6) (neg2 b87) (neg2 b68) b75 (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b15 : v 15 := u8x3 (d13147 v h) b95 b3 b94 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2191 b69 b46 (neg2 b87) b48
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b73 : v 73 := u5x1 h.g18.c2269 b43 b46 b75 b48
  exact u2x2 (d7926 v h) (neg2 b73) b17

theorem d13367 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 156 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u8x0 (d13366 v h) (neg2 b6) (neg2 b156) (neg2 b18) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b3 : ¬ v 3 := u7x0 (d13365 v h) (neg2 b41) (neg2 b6) (neg2 b87) (neg2 b68) b75 (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b15 : v 15 := u8x3 (d13147 v h) b95 b3 b94 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b43 : v 43 := u5x0 h.g18.c2272 b73 b46 (neg2 b87) b48
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b19 : ¬ v 19 := u4x1 h.g5.c428 (neg2 b18) (neg2 b42) (neg2 b43)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b51 : ¬ v 51 := u4x3 h.g8.c708 (neg2 b42) (neg2 b43) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b50)
  have b161 : ¬ v 161 := u3x0 h.g26.c3513 (neg2 b91) b51
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d13368 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 41 ∨ v 71 ∨ ¬ v 6 ∨ v 95 ∨ ¬ v 68 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b15 : v 15 := u8x3 (d13147 v h) b95 b3 b94 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  exact u5x5 h.g20.c2838 b58 b69 b62 b71 b64

theorem d13369 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 69 ∨ ¬ v 15 ∨ v 71 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  exact u5x5 h.g20.c2838 b58 b69 b62 b71 b64

theorem d13370 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 43 ∨ ¬ v 6 ∨ v 230 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d13371 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 156 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : ¬ v 4 := u8x0 (d13366 v h) (neg2 b6) (neg2 b156) (neg2 b18) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b41 : ¬ v 41 := u8x0 (d13367 v h) (neg2 b6) (neg2 b156) (neg2 b18) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b3 : v 3 := u9x0 (d13368 v h) b41 b71 (neg2 b6) b95 (neg2 b68) b58 (neg2 b11) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b197 : v 197 := u5x2 (d13170 v h) b5 (neg2 b68) b75 (neg2 b1)
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b57 : v 57 := u7x0 (d13370 v h) (neg2 b43) (neg2 b6) b230 b58 (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  exact u2x2 h.g46.c6553 (neg2 b276) b244

theorem d13372 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 71 ∨ v 69 ∨ ¬ v 105 ∨ ¬ v 156 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b96 : ¬ v 96 := u5x4 h.g20.c2837 b58 b69 b62 b71
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  exact u5x5 (d13143 v h) b58 b93 b96 (neg2 b156) b101

theorem d13373 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 230 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  exact u7x7 (d10463 v h) (neg2 b11) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)

theorem d13374 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b6 : ¬ v 6 := u7x0 (d13371 v h) (neg2 b156) (neg2 b18) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b57 : v 57 := u7x0 (d13373 v h) (neg2 b5) (neg2 b43) b230 b58 (neg2 b11) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b71 : v 71 := u8x1 (d13372 v h) (neg2 b57) b69 (neg2 b105) (neg2 b156) b58 (neg2 b11) (neg2 b1)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3754 (neg2 b198) (neg2 b96) b59

theorem d13375 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 72 ∨ ¬ v 71 ∨ v 41 ∨ ¬ v 105 ∨ ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 68 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b6 : ¬ v 6 := u10x3 (d13362 v h) (neg2 b17) b41 (neg2 b4) b95 (neg2 b18) (neg2 b68) b58 (neg2 b11) (neg2 b1)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13376 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 3 ∨ v 41 ∨ v 58 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  exact u4x4 (d7986 v h) b3 b41 b57 b194

theorem d13377 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 114 ∨ v 41 ∨ ¬ v 105 ∨ ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 68 ∨ v 58 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b57 : v 57 := u5x0 (d13376 v h) b3 b41 b58 (neg2 b158)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b72 : v 72 := u11x1 (d13375 v h) (neg2 b57) (neg2 b71) b41 (neg2 b105) (neg2 b4) (neg2 b18) (neg2 b68) b58 (neg2 b11) (neg2 b1)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  exact u3x3 h.g23.c3219 (neg2 b116) (neg2 b72) b3

theorem d13378 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b156 : ¬ v 156 := u6x0 (d13374 v h) (neg2 b18) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b41 : ¬ v 41 := u4x2 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b42)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b57 : v 57 := u5x0 (d13376 v h) b3 b41 b58 (neg2 b158)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b71 : ¬ v 71 := u10x0 (d13377 v h) b114 b41 (neg2 b105) (neg2 b4) (neg2 b18) (neg2 b68) b58 (neg2 b11) (neg2 b1)
  have b96 : ¬ v 96 := u5x4 h.g20.c2837 b58 b69 b62 b71
  have b72 : v 72 := u5x4 h.g20.c2836 b58 b69 b62 b71
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b163 : v 163 := u8x6 (d13208 v h) b127 b23 b63 (neg2 b13) b22 b62 (neg2 b11)
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d13379 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 72 ∨ ¬ v 5 ∨ v 74 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u5x0 h.g11.c1139 (neg2 b69) b74 b75 (neg2 b72)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13380 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 71 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : ¬ v 18 := u5x0 (d13378 v h) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b5 : v 5 := u4x3 (d7872 v h) b75 b74 (neg2 b68)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b72 : v 72 := u5x4 h.g12.c1400 b18 (neg2 b73) b22 b71
  have b69 : ¬ v 69 := u6x0 (d13379 v h) (neg2 b72) (neg2 b5) b74 b75 (neg2 b1)
  have b24 : v 24 := u5x4 h.g12.c1402 b18 (neg2 b73) b22 b71
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b235 : ¬ v 235 := u3x1 h.g54.c7285 (neg2 b364) b6
  have b125 : ¬ v 125 := u7x0 (d13213 v h) (neg2 b197) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b127 : v 127 := u15x6 (d13222 v h) b18 (neg2 b10) (neg2 b72) b235 b71 (neg2 b197) b22 b62 b69 (neg2 b5) b163 (neg2 b11) b75 b2
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d13381 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 115 ∨ ¬ v 72 ∨ v 231 ∨ v 195 ∨ v 22 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b35 : v 35 := u3x2 h.g28.c3744 (neg2 b197) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b235 : v 235 := u5x4 h.g42.c5645 b22 b38 b163 b54
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d13382 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : ¬ v 18 := u5x0 (d13378 v h) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b5 : v 5 := u4x3 (d7872 v h) b75 b74 (neg2 b68)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b24 : v 24 := u5x4 h.g12.c1402 b18 (neg2 b73) b22 b71
  have b72 : v 72 := u5x4 h.g12.c1400 b18 (neg2 b73) b22 b71
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b69 : ¬ v 69 := u6x0 (d13379 v h) (neg2 b72) (neg2 b5) b74 b75 (neg2 b1)
  have b3 : ¬ v 3 := u6x0 (d13380 v h) b71 (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b6 : v 6 := u9x0 (d13381 v h) (neg2 b115) (neg2 b72) b231 b195 b22 (neg2 b5) (neg2 b11) (neg2 b1)
  have b95 : v 95 := u8x0 (d13147 v h) b3 b94 b15 (neg2 b68) (neg2 b6) (neg2 b11) (neg2 b1)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b57)
  exact u5x5 h.g20.c2838 b58 b69 b62 b71 b64

theorem d13383 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 72 ∨ ¬ v 71 ∨ v 209 ∨ v 137 ∨ v 245 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d13384 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 71 ∨ v 209 ∨ v 137 ∨ v 245 ∨ v 113 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : v 12 := u7x0 (d13383 v h) (neg2 b72) (neg2 b71) b209 b137 b245 b261
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d13385 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 336 ∨ v 333 ∨ v 72 ∨ ¬ v 71 ∨ v 195 ∨ v 19 ∨ ¬ v 5 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b180 : v 180 := u2x1 h.g51.c7034 (neg2 b334)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b61)
  exact u5x5 h.g20.c2842 b58 b69 b62 b63 b72

theorem d13386 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 72 ∨ ¬ v 71 ∨ v 283 ∨ v 173 ∨ v 209 ∨ v 245 ∨ v 282 ∨ v 74 ∨ ¬ v 68 ∨ v 241 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b5 : v 5 := u4x3 (d7872 v h) b75 b74 (neg2 b68)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b38 : v 38 := u10x9 (d11346 v h) (neg2 b84) b173 b209 b210 b174 b246 b305 b245 (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c695 (neg2 b37) (neg2 b38) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u2x2 h.g47.c6619 (neg2 b284) b244

theorem d13387 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13361 v h) (neg2 b11) b75 (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b61 : v 61 := u4x0 (d13239 v h) (neg2 b11) b75 (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b18 : ¬ v 18 := u5x0 (d13378 v h) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u4x3 (d7872 v h) b75 b74 (neg2 b68)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b113 : ¬ v 113 := u3x0 (d12991 v h) (neg2 b105) (neg2 b5)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b71 : v 71 := u5x0 (d13382 v h) (neg2 b68) (neg2 b11) b75 (neg2 b1)
  have b72 : ¬ v 72 := u8x0 (d13384 v h) (neg2 b71) b209 b137 b245 b113 (neg2 b11) (neg2 b1)
  have b23 : v 23 := u5x3 h.g12.c1406 b18 (neg2 b73) b22 b72
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b12 : ¬ v 12 := u12x0 (d13385 v h) b336 b333 b72 (neg2 b71) b195 b19 (neg2 b5) b58 (neg2 b61) (neg2 b11) (neg2 b1)
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b3 : v 3 := u19x0 (d13386 v h) b210 b174 b246 b72 (neg2 b71) b283 b173 b209 b245 b282 b74 (neg2 b68) b241 b58 (neg2 b61) (neg2 b11) b75 (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d13388 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 12 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 71 ∨ v 58 ∨ ¬ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b76 : ¬ v 76 := u8x3 (d12046 v h) b22 b209 b245 b6 b12 (neg2 b71) b137
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b126 : ¬ v 126 := u7x0 (d13215 v h) (neg2 b198) b22 b62 (neg2 b5) b163 (neg2 b11)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g37.c4713 b6 b122 b43 (neg2 b199)
  have b208 : ¬ v 208 := u5x3 h.g40.c5263 b21 b127 b163 b235
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d8060 v h) b273 b275 b276 b274

end Cached8101.EightSquare
